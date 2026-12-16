# Classification 交接

2026-12-15 12:02 UTC。模块路径相对 [UniqueCFT](../../output/UniqueCFT/)，本分工的源文件留在共用工作树，未经提交或合并。变更集中在以下路径，草稿仅用于探查和审计，不能导入证明。

## 当前入口

- [Lattice/Report/Response/Orbit](../../output/UniqueCFT/Lattice/Report/Response/Orbit.lean) 已严格通过。以 07 的 `channel/iteration.md` 为依据。对 `O : Orbit P s n`，`O.Converges` 只要求每个固定宽度 m 的有限表各原子概率随层数收敛。全表弱收敛也足够，见 `Orbit.converges_of_weak`。`Orbit.Converges.limit` 给出实际格距列，`.geometric` 消去初始尺度并允许变更归一测试，`.full` 把两套起点、字母表和归一窗皆可不同、倍率对数比无理的轨道接到 `UniqueFullLimit ν`。还需证明实际字母概率收敛。`Report.exists_interior_test` 和 `Report.exists_large_incommensurable` 提供允许的测试和任意大倍率对。
- [Response/Block](../../output/UniqueCFT/Lattice/Report/Response/Block/) 的 `Proof`、`Allowed`、`Mass`、`Calibration`、`Compact` 接入 landing 的 `Protocol` 和真实临界态。先有真实有号主项、零主项两端协方差增益、有限阵列噪声估计，再得 `P.window_square`、`P.window_error`、`W.mass_error`、`P.second_rate`、`P.calibration`、`P.reference_bounds`、`P.second_bounds`。这些是 (1) 到 (5) 中的无条件二阶矩与归一增益控制，真实条件外表比较由 landing 接。
- [Response](../../output/UniqueCFT/Lattice/Report/Response/) 还给出紧支奇响应、`Magnetic.regular_bit`、校准扰动、有号非定向极限 `Magnetic.critical_tendsto` 与平移不变 `Magnetic.critical_shift`。上游用 `Mixing.signedDeterminant ν`。 [Seam](../../output/UniqueCFT/Lattice/Report/Seam/) 含 98 格胞几何、漏缝覆盖与屏蔽终端 `Seam.terminal`。

## 最新刚性入口与下一步

- [Model/Report/Grid](../../output/UniqueCFT/Model/Report/Grid.lean)、`Readout`、`Separate`、`Endpoint` 已严格通过。真实轨道提供 `O.grid hn : Selection.ChartGrid ℕ` 与 `O.signal m f k`。`O.readout` 为固定宽 m 的实表余弦读数给出 `ReadsAtScale`，`Report.separating_cosine` 用任意不同的稳定切线选出支撑在半径 1/4 内的分离测试。`Orbit.AtomBudget.endpoint` 及 `local_rigidity_of_budget` 在每个有限表各原子的共同幂预算及能量记忆前件下得到局部刚性。无需对全体切线预设伸缩，只在所选集合 G 上要求 `StableOn`。
- [Selection/ChartTrim](../../output/UniqueCFT/Selection/ChartTrim.lean) 及 [ChartTrimEndpoint](../../output/UniqueCFT/Selection/ChartTrimEndpoint.lean) 已严格通过，进一步去掉能量记忆前件。若有 `BoundedEnergy g Y U E` 与 `HasPowerBudget g Y U d E z`，则远离两端时能量必趋零，因为任一远离零值的步都要支付严格正的能量增量。裁去固定层数不改变端点极限。`endpoint_rigid_of_bounded_readouts` 和 `ReadsAtScale.close` 可直接用于固定误差的有限坐标读出，避开 `flow/fixed.md` 的不动点编码与重启步骤。
- 下一条声明拟为 `Orbit.endpoint_of_bounded_atoms`。在 `Model/Report/Endpoint` 的 `AtomBudget`、`SignalBudget` 中把 `FiniteMemory (O.grid hn) (magneticOrbit ν p) G V E` 换为 `BoundedEnergy (O.grid hn) (magneticOrbit ν p) V E`，将终端组合改用 `Selection.endpoint_rigid_of_bounded_readouts`。先核对 plane_entropy 的 `Model.Report.BudgetEntry` 进度，他在接单点条件概率的有限坐标逼近，比逐原子版本更直接。landing 已交付 `Lattice.Report.UniformConditional` 的 `Orbit.settles_iff`。
- 未闭合项为实际格点在局部图内的有界能量、幂次步进估计及可求和误差。参照 `20261215-unique-cft/work/rigidity.md`、`rigidity-actual.md`、`rigidity-posterior.md`，通用 `Selection.ChartHyperbolic` 等不能视为已经验证了真实解析图和谱。若只得后验反向误差的收缩型估计，可将 `ChartPosteriorReadout` 的最后一个端点再裁去固定 h 层，用 `HasPowerBudget.small_trim` 代替依赖记忆的 `endpoint_zero`。

## 其他未合并入口

- `Limit/Classification*` 的任意非零竞争极限和标度维数唯一性，`Analysis/Incommensurable*`、`Limit/TwoMesh*` 两网格全列收敛判据，`Analysis/ConcaveArm*` 修复 `collar.md` (1) 的凹函数割线方向并给原式反例。
- `Observation/Likelihood*`、`Observation/Entropy*`、`Observation/FiniteDifference*`、`Conformal/ObservationBoundProjection`、`Conformal/ObservationBoundDensity*`、`Conformal/Deformation/Partition*` 及同目录的 `PathProfile`、`PathGrid`、`PathBounds`、`PathFull`、`PathComplete`。真正拼合由 full 的 `Conformal.ObservationBoundPath` 接，详见 [观察](../OBSERVATION.md)。
- `Entropy/Planar/Partition/{Bisection,Span,Corner,Generation}` 给投影范数逼近、可数生成以及 `CountableUnits.matrix_of_corner`。

## 核验

每个完成模块在 `output/` 以 `./check UniqueCFT/…lean -DwarningAsError=true` 单独增量检查。最近通过的是 `./check UniqueCFT/Selection/ChartTrimEndpoint.lean -DwarningAsError=true`，自有后台已全部回收。 `draft/ResponseProof.lean` 首轮审计覆盖 49 个响应和几何模块的 221 个公开声明，检查了 14053 个导入。此审计截止 `Block/Mass`，其后 `Block/{Second,Calibration,Compact}`、`Response/Orbit*`、`Model/Report`、`Selection/ChartTrim*` 只做了各文件严格增量检查。早期观察链、平面分割也做过相同审计。全库构建、接入 Comparator 与最终审计由主会话负责，本分工没有运行。

## 2026-12-15 15:48 UTC 续记

本轮按主端指示结束 classification 分工，已停写 Lean，所有本端检查进程均退出。下列文件相对 [UniqueCFT](../../output/UniqueCFT/)，扩展名均为 `.lean`，未提交、未合并。各文件均在 `output/` 独立执行 `./check UniqueCFT/…lean -DwarningAsError=true` 严格增量通过。其他端对依赖的后续变更需由主端按依赖次序复验。本端未跑全集成、最终公理检查、Comparator 或整库重建。

### 最新入口

- [GroveVectorField](../../output/UniqueCFT/Analysis/Rigidity/Velocity/GroveVectorField.lean) 的 `UniqueCFT.Rigidity.Velocity.Grove.vector_field hf hz η ε hη he` 对任意有限维实内积空间、在零点解析且零值的自映射 f，在足够小闭球上给出同一个场 U，适用于每一非零残差。结论含单位速度界、边界严格内向、`‖Df(x)(Ux)‖≤D‖f x‖^(1−η)`、平方残差的导数下界、两点单侧对数增量。这里 `hη : η ∈ Set.Ioo (0:ℝ) 1`，`he : 0 < ε`。没有中心维数上界、锥存在或手工速度输入。关键中间环节为 `Grove.fit`、`Grove.transition`、`Grove.prefix`，从每层父测试到整个子球共同可行速度，再与其他端的实解析有限点选择、有限树和 `Pass.field` 合成。
- [TariffStay](../../output/UniqueCFT/Analysis/Rigidity/Chain/TariffStay.lean) 的 `Tariff.stays hx hu` 已给出第一变分的球内可行性，为本端最后一次核验。后续按最新主端进度接 `Chain.Tariff.Decrease`、`WeakPrimitive`、`Germ.Control`。若需含零点的端对端估计请找 rigidity_gap。
- [Spatial/Neighborhood](../../output/UniqueCFT/Model/Report/Spatial/Neighborhood.lean) 的 `Radial.cube_neighborhood` 从支撑、格点对称和稳定切线给出立方对称强解析图、真实轨道和紧分裂，以及 `L.state.PosteriorUnique`。沿 [Spatial/Hereditary](../../output/UniqueCFT/Model/Report/Spatial/Hereditary.lean) 的 `cube_hereditary` 只需该图上的 `L.germ.Control`。landing 已报告 `Model/Report/Spatial/ActualRelative` 的 `L.relative hu` 可用。经 [HereditaryLimit](../../output/UniqueCFT/Model/HereditaryLimit.lean) 的 `s.hereditary_cft` 接全局唯一性由主端负责。切勿将本组局部结果视为题面已闭合。

### 变更范围

- `Analysis/{LpBox,CompactGraph}`，`Lattice/Report/Radial/{State,Read,Limit,Map,Initial,Reset,Suffix}`，`Model/Report/{Slot,Dynamics,Fiber,Initialization,History,Forget,Energy,Fixed,Distinguish,Isolated}`，`Selection/{ChartFiber,ChartFiberShift,ChartEnergy}`。其中 Dynamics、History 后由 coulomb 调整并复检。
- `Analysis/Rigidity/{Contraction,Coordinate,Drift,Error,Residual,Growth,Slice,Jacobian}`，`Selection/{ChartGerm,ChartResolution,ChartBranch,ChartNearby,ChartTransfer}`，`Lattice/Report/Projection/{Pull,Parity}`，`Model/Report/Probe{,Support,Window,Local,Center}`。
- `Lattice/Report/Lift/{Paired,Compact,Density,Simplex,Series,Diagonal,Weighted,Family,Completion,WithinLimit,Iterate}`，`Model/Report/{Even,Synchronous,Physical,Analytic,StrongSpectrum,AnalyticEnergy,StrongObserve,Split}`。
- `Selection/{Hereditary,HereditaryPath,PassageGain,Descent,RepeatedDrop,DescentSet,HereditaryLimit}`，`Model/HereditaryLimit`。
- `Model/Report/{AnalyticRaw,TrialSegment,TrialQuadratic,TrialLimit,PolymerChart,TrialPartition,TrialTrace,TrialJet,Linearization,JetSpectrum,JetRegular}`，`Analysis/Normal/{Approach,Trace,SmallTrace,TraceJet,Restriction}`，`Selection/{ChartRegular,ChartSubspace}`，`Lattice/Report/Arc/{Ray,Preserves}`，`Model/Report/Spatial/{Sector,Plane,Restrict,CubeChart,Neighborhood,Energy,Hereditary}`。
- `Analysis/Rigidity/Chain/{Speed,Step,Velocity,Advance,Exact,LocalStep,StepCenter,HilbertSpeed,HilbertCenter,Relax,MildAdvance,MildExact,MildSpeed,MildCenter,TariffStay}`，`Selection/{ChartStep,ChartHilbert,ChartMild}`。此前的强、弱同步速度路线仍需各自的统一速度输入。当前 `Grove.vector_field` 经对数速度及代价路线替代这一环。
- `Analysis/Rigidity/Velocity/{Support,Project,Switch,Directed,Clip,Localize,Patch,Net,Color,VariableClip,ProjectBudget,ProjectPair,ProjectFamily,ProjectMixed,CircuitMotion,Perspective,PerspectiveMinimum,PerspectiveIncrement,GroveTransition,GrovePrefix,GroveSquareData,GroveVectorFinalize,GroveVectorField}`。其中 `Perspective.Bundle.project_increment` 允许对共同紧凸仿射图族在每一点分别选择最优斜率。该支、`ProjectMixed`、`CircuitMotion` 为探索支，未经全局使用核对。最终应用以磁盘实际 import 链为准。
