//! Parallel GC mark phase using work-stealing.
//!
//! Each thread walks a private DFS stack and shares surplus subtrees with thieves.
//! `fetch_or(GC_MARK)` claims nodes not already marked. Must run
//! before [`GcSweepExecutor`](super::GcSweepExecutor) and after all executor threads have joined.

use super::super::{
    LEAF_SIZE_LOG2,
    hashtable::{Idx, NodeStore},
    status,
};
use crossbeam::deque::{Steal, Stealer, Worker};
use std::sync::atomic::{AtomicUsize, Ordering};

pub struct GcMarkExecutor<'a, Meta: Default + Sync> {
    mem: &'a NodeStore<Meta>,
    roots: &'a [(Idx, u32)],
    threads_cnt: usize,
    retain_results: bool,
}

pub struct GcMarkOptions {
    pub threads_cnt: usize,
    pub retain_results: bool,
}

impl<'a, Meta: Default + Sync> GcMarkExecutor<'a, Meta> {
    pub fn new(
        mem: &'a NodeStore<Meta>,
        roots: &'a [(Idx, u32)],
        options: GcMarkOptions,
    ) -> Self {
        Self {
            mem,
            roots,
            threads_cnt: options.threads_cnt,
            retain_results: options.retain_results,
        }
    }

    pub fn run(&self) -> usize {
        let timer = std::time::Instant::now();
        let (queues, stealers) = new_work_queues(self.threads_cnt);
        let pending = AtomicUsize::new(self.roots.len());
        seed_roots(&queues[0], self.roots);

        let count = std::thread::scope(|scope| {
            let mut jobs = Vec::new();
            for queue in queues {
                let worker = MarkWorker {
                    mem: self.mem,
                    queue,
                    stealers: &stealers,
                    pending: &pending,
                    count: 0,
                    local: Vec::new(),
                    retain_results: self.retain_results,
                };
                jobs.push(scope.spawn(move || worker.run()));
            }
            jobs.into_iter().map(|job| job.join().unwrap()).sum()
        });

        println!("Time spent on gc mark executor: {:?}", timer.elapsed());
        count
    }
}

fn new_work_queues(threads_cnt: usize) -> (Vec<Worker<(Idx, u32)>>, Vec<Stealer<(Idx, u32)>>) {
    let mut queues = Vec::with_capacity(threads_cnt);
    let mut stealers = Vec::with_capacity(threads_cnt);
    for _ in 0..threads_cnt {
        let q = Worker::new_lifo();
        stealers.push(q.stealer());
        queues.push(q);
    }
    (queues, stealers)
}

fn seed_roots(queue: &Worker<(Idx, u32)>, roots: &[(Idx, u32)]) {
    for &root in roots {
        queue.push(root);
    }
}

struct MarkWorker<'a, 'b, Meta: Default + Sync> {
    mem: &'a NodeStore<Meta>,
    queue: Worker<(Idx, u32)>,
    stealers: &'b [Stealer<(Idx, u32)>],
    pending: &'b AtomicUsize,
    count: usize,
    local: Vec<(Idx, u32)>,
    retain_results: bool,
}

impl<Meta: Default + Sync> MarkWorker<'_, '_, Meta> {
    fn run(mut self) -> usize {
        loop {
            match self.next_item() {
                Some((idx, sl2)) => self.visit(idx, sl2),
                None if self.pending.load(Ordering::Relaxed) == 0 => break,
                None => std::thread::yield_now(),
            }
        }
        self.count
    }

    fn next_item(&self) -> Option<(Idx, u32)> {
        self.queue.pop().or_else(|| {
            self.stealers.iter().find_map(|s| match s.steal() {
                Steal::Success(item) => Some(item),
                _ => None,
            })
        })
    }

    fn visit(&mut self, idx: Idx, sl2: u32) {
        // One pending token covers this complete private traversal, including
        // descendants that have not been discovered yet.
        self.local.push((idx, sl2));
        while let Some((idx, sl2)) = self.local.pop() {
            let node = self.mem.get(idx);
            // Only this phase sets the bit; sweep starts after every marker joins.
            if node.status.load(Ordering::Relaxed) & status::GC_MARK != 0 {
                continue;
            }
            let prev = node.status.fetch_or(status::GC_MARK, Ordering::Relaxed);
            if prev & status::GC_MARK != 0 { continue; }
            self.count += 1;
            if sl2 > LEAF_SIZE_LOG2 {
                self.local
                    .extend(node.parts().map(|child| (child, sl2 - 1)));
                if self.retain_results && prev & status::FINISHED != 0 {
                    self.local.push((node.cache.get_value(), sl2 - 1));
                }
                self.share_frontier();
            }
        }
        self.pending.fetch_sub(1, Ordering::Relaxed);
    }

    fn share_frontier(&mut self) {
        if self.local.len() >= 16 && self.queue.is_empty() {
            let count = self.local.len() / 2;
            // Transfer coverage from the current traversal to new queue tokens
            // before thieves can observe any of the published roots.
            self.pending.fetch_add(count, Ordering::Relaxed);
            for item in self.local.drain(..count) {
                self.queue.push(item);
            }
        }
    }
}
