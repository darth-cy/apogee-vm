# tree

The proof tree: `Deployment`, the classes a deployment runs, each `Deployed` with its menu, its table, the program its image derives and its identity; the admitted list, the `NodeInput` every node takes, and `recursion::cost` at a class's table. `NodeSetup` (`node`): the classes' prover setups, a node proved at a layer, a block's `routes` (each shape with its batches' leaf class, affordable classes only), memory estimates and fan-ins, each `recursion::cost::fan_in` of its class's table. `job`, `graph` (`JobGraph`), `schedule` (`Scheduler`, `Policy`, `Fit`, `ScheduleError`): the jobs, the order and the scheduler, which runs nothing, joins balanced until the end and refuses a tree it cannot form; `prove`: the tree on one machine to a `FinalProof`, verified under the caller's admitted list, each proof kept only until its last reader starts. `std`.

Specified in [orchestration.md](../../docs/spec/orchestration.md) §1, §1.2, §1.4, §1.5, §2–§4, §6.
