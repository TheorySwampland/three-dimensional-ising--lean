# Euclidean, lattice and polygon estimate

## 2026-12-15 15:53 UTC 复核接线

主端已完成 `Model.UniqueLimit` 与 `Comparator.Unique` 的增量检查，见 [主端记录](../check/unique-incremental.log)。[公理输出](../check/unique-axioms.log) 中 `UniqueCFT.unique_cft_limit` 和题面原名 `exists_unique_cft_limit` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。正式 Comparator 判定和整库复核由主端记录。本组未运行 Comparator，未对外发布。

Lacia 依主端要求停止本组开发。下列 136 个本轮工作文件均经过单文件 `./check` 增量严检，已复核各自的 `.olean` 均存在且时间不早于源文件。各分支仍在本地未合并工作树，部分为可供复查的备用路线。所有路径相对 `output/UniqueCFT/`。无待收回进程。个人早期草稿 `draft/EuclideanFarCheck.lean` 未导入，原位保留。

* 多边形物理费用与上界由 `Lattice/Inner/Polygon/{Short,Deficit,RadialBound,Band,Middle,Fold,ArcPrice,ShoulderTime,FarArm}.lean` 和 `Entropy/Inner/Polygon/Subarc.lean` 接到 `FarArmBound.polygon_bounds`。
* 远臂两翼及角窗由 `Entropy/Inner/Far/{Arm,Frame,Strip,Roof,Cover,Bearing,Debit}.lean` 和 `Lattice/Inner/Far/{Density,Penalty,Point,Angle,ShellSize,Shell,SectorWindow,ShellWindow}.lean` 交给 coulomb。
* 孤立角和定端变分见 `Entropy/Loop/Fillet/{Slide,Cesaro}.lean`、`Lattice/Loop/Fillet/Cesaro.lean`、`Entropy/Loop/Corner/{AllRay,AllCompare,AllForce}.lean`、`Entropy/Loop/Turn/{VelocityLaw,Velocity}.lean`。
* 曲切环端见 `Entropy/Collar/{Cap,Inset,Trail,TrailRoot,Aligned,Aperture,Barrier,Short,Scale,Swivel,Room}.lean`、`Lattice/Collar/{Mesh,Envelope}.lean`、`Model/Loop/{MeshExact,CollarExact}.lean`，给 `FixedArmLimit.exists_probe_envelope`。
* 两环比较见 `Entropy/Repair/{Branch,Trace,Start,PairTrap,SignedArc,Trap,StartDisk,ExitBranch,Exit,UpperLocal,UpperDisk}.lean`、`Geometry/Arc{Touch,Rolling,Endpoint,Interior,Ball}.lean`、`Geometry/Repair/{OuterChord,OuterPoint,ShiftBound}.lean` 和 `Entropy/Repair/Join/{Track,Tracked,Offset,WindowTrap,Matched}.lean`。rigidity_gap 接入 `Model/Loop/Join/Inside`。
* 内向门见 `Entropy/Splice/Inward/{Origin,Cavity,Push,Contract}.lean`、`Lattice/Loop/Splice/Inward/{Panel,Lift}.lean`、`Model/Loop/Splice/Inward/Exact.lean`。与 rigidity_gap 的 Center 同供 `h.inward_corners`，`p.lift_support` 给 direct_ising。Cavity 的 `tight_width` 已消重并连下游严检。
* 下列解析分支相对 `Analysis/Rigidity/`。牛顿轨迹见 `Newton/{Regular,TrackOrder,TrackBranch,TrackDistance,TrackRecenter,TrackControl,TrackRegular,Shift}.lean`。形式收敛代入和 Picard 逆函数 `inverse_of_jet` 见 `Approx/{SubstCoefficient,Subst,DerivativeRename,ConvRename,ConvShear,Derivative,Agree,Picard,PicardBound,Inverse}.lean`。差分降阶见 `Profile/{RadialParent,RadialBox,RadialAbsorb,GapDrift,GapFurther}.lean`。一般偏导链式见 `Gradient/Chain.lean`，三角面积见 `Chain/Projection.lean`。
* 判号投影见 `Curve/{IndexBase,IndexAdd,IndexQuery,IndexSwap,Index,Project}.lean`。与 locality 的 Side、Jump，compact_orbit 的 IndexTests 和 scale 的 RootTests 共同提供指定非零等式根上的 `project`。
* 固定有限样本的速度估计及备用扩张见 `Velocity/{Sample,Angular,AngularProbe,AngularFamily,Angles,Ratio,RatioIdentity,RatioChart,OrderedAngles,AngularMix,OrderedJoint,OrderedStage,OrderedExtension,LogExtension,PowerExtension,StageMono,PrescribedLinear,PrescribedExtension,CircuitEnvelope,LogStage,LogStageBall}.lean`。这些结果单独使用时样本数或扩张次数固定。
* 无深度限制的主线见 `Velocity/{Grove,GroveChart,GroveJoin,GroveInitial}.lean`。与 central、harmonic、ssa、coulomb、rigidity_gap 等组接通，构造任意深度逆向树的深度优先叶序及实直线选择证书。`Grove.Motion.allocate` 在选定统一的 q 和 δ 后，任意 n 与更小半径 r 均有初始速度 `(-Real.log r) • x` 属于 K。GroveChart 的 `chart_leaf` 已消重。经 landing、classification 的投影与极限，`GroveVectorField` 调用本定理，供 `Chain/TariffVelocity` 与 `Chain/TariffLocal`。`Velocity/GroveLocated.lean` 另给 `Motion.located`，可将频率约束带到闭端。

本组下一步仅在主端复核发现具体问题时按对应模块定位。保留本地源码、增量对象和上游输入。下文为旧端记录。

## 旧端记录

2026-12-15 12:02 UTC. Paused for the 1% handoff. No running checks. Paths below are relative
to `output/UniqueCFT/`. The final lattice uniqueness theorem remains
open in the unit.

## Checked entry point

* `Field/Similarity`, `Field/ReflectionMixed` and
  `Conformal/Distribution` implement the separated similarity law,
  reflected one-point versus three-point Cauchy–Schwarz, and the passage
  between time Ward identities and their smeared forms.
* `Lattice/Mirror/Mixing` and `Lattice/Mirror/Relative` give odd mirror
  gains in infinite volume from finite folded Ising measures. Key
  consumers use `Mixing.exists_even_odd_boxes`,
  `Mixing.exists_even_odd_exterior` and `Mixing.exists_mirror_exterior`.
* `Lattice/Strip/Lower/Canonical` gives `planeStrip_canonical` from the
  fixed rectangle transfer along the actual sequence. The lower argument
  and identification of the canonical rate are in `Entropy/Strip/Lower`.
* `Lattice/Inner/Probe`, `Lattice/Inner/Profile`, `Entropy/Inner` and
  `Selection/Inner` give the finite probe loss, a horizontal mask arm law,
  the angular pressure formula, the full and masked arm derivative and
  slope identities, and the retained masks for `inner.md`. The saturation
  passage belongs to the scale branch.
* `Geometry/Polygon`, `Entropy/Inner/Polygon`,
  `Selection/Inner/Polygon` and `Lattice/Inner/Polygon` cover the
  geometric straight edge, common arc and scalar absorption steps in
  `polygon.md`. The main namespace for the physical result is
  `UniqueCFT.Selection.FiniteArm`.

## Polygon proof

`Lattice/Inner/Polygon/Comparison.lean` gives `RadialBudget.endpoint`
from the radial polygon comparison (5) and a one-sided finite change in
square size by 4/3. `EndpointBudget.bounds` combines that with the common
arc input `SeamBudget`, scalar ranges and `Reserve` to yield both
`PolygonMean` and `PolygonLoss`. The fixed label is uniform in [1/16,1/12].
Two endpoint values suffice. `PolygonLabel.smoothed_charge` only uses
the positive part of the corrected entropy increment. The proof uses
an inequality between the label derivative and the horizontal right
slope via a sum of n elongated regions, concavity and convergence at each
fixed test length. It avoids simultaneous differentiation in n directions.
All statements through this reduction have passed incremental checks.

The follow-up `Lattice/Inner/Polygon/SquareBound.lean` proves
`square_of_finite` and `RadialBudget.bounds`. The finite wing estimate
now suffices. The generic `Polygon.wingGap_le` shrinks both wings, the
disk comparison `FiniteRectangle.long` covers an arbitrary right wing,
and `InSlab.increment_le` bounds the excess horizontal increment of any
convex body with a full rectangular middle. Apply `square_increment`
to the two successive elongations of the square and control each
shifted unit-arm term by `PolygonLabel.shiftedArm_smooth`.

## Final increment

`Lattice/Inner/Polygon/Finite.lean` connects the proved physical
`finite_rectangle ν` from the coulomb branch. `exists_squareBudget ν hα`
has no geometric premise. `RadialBudget.physical` now takes only
`RadialBudget`, `SeamBudget`, scalar ranges and `Reserve`.

All current edits remain uncommitted. The last `MirrorInnerAudit`
checked 119 theorems and 12614 imports through `Polygon/SquareBound`.
The following additions passed individual `./check` runs after that audit
and have not been merged into the complete Lake or Comparator check.

* `Lattice/Inner/Polygon/{Finite,Upper}.lean` includes the physical
  square result and the statement `RadialUpper` of (4).
* `Geometry/Polygon/Thickness.lean` and
  `Entropy/Inner/Polygon/{Regular,Radial}.lean` include
  `radial_ac` up to the disk endpoint, and `cost_disk` there.
* `Selection/Inner/Polygon/{Fundamental,Discount,Backward}.lean`
  provide `PolygonLabel.compare_backward` for two absolutely continuous
  profiles meeting at the disk. It handles the singular power and
  common time shift by Fubini, using no pointwise integrability
  assumption at exceptional times.

## Next declaration

Resume in `Lattice/Inner/Polygon/Short.lean` to prove
`residual ν (fun _ => 1) (side n q (exp s) / exp s) s ≤ endpointKernel γ (log q-s) * (n:ℝ)^γ * rawPolygonMoment ν γ s`
for n ≥ 2, q > 0, s < log q, γ > 0. Apply
`slopeMoment_pointwise` at the minimum of 1 and the relative side,
using `profileRemainder_antitone`. The relative side is at least
(log q − s)/n by the exponential tangent inequality and
`tan_bounds`.

Then prove `RadialLower ν p K → RadialUpper ν α p H → RadialBudget ν α p γ E 0`
for 0 < p ≤ γ ≤ 1/4 with an explicit or existential E. Apply
`PolygonLabel.compare_backward` with L = log u, q = u times exp s.
A common upper envelope is the sum of the two upper errors G_n and G_2
plus a constant times n^γ times (rawPolygonMoment + cutSlope for baseMask).
Cancel the two exact π coefficients. Use `rawPolygonMoment_smooth`,
`armReading_one_le_moment` and the weighted mask bounds for the result.

The coulomb branch owns `Inner/Radial/` for (2) to (3), with the precise
`RadialLower` in `Lattice/Inner/Radial/Definition.lean`. The signed
variation (2), upper bound (4), and `SeamBudget` from the full branch
require separate verification. Read their handoffs before resuming.
No statement conditional on these estimates proves uniqueness by itself.

## Incremental check

Run from `output/` with the existing dependency cache.

```sh
./check UniqueCFT/Lattice/Inner/Polygon/Finite.lean -DwarningAsError=true
./check UniqueCFT/Lattice/Inner/Polygon/Upper.lean -DwarningAsError=true
./check UniqueCFT/Entropy/Inner/Polygon/Radial.lean -DwarningAsError=true
./check UniqueCFT/Selection/Inner/Polygon/Backward.lean -DwarningAsError=true
./check ../draft/MirrorInnerAudit.lean -DwarningAsError=true
./check ../draft/MirrorStripAudit.lean -DwarningAsError=true
./check ../draft/MirrorAudit.lean -DwarningAsError=true
./check ../draft/SimilarityAudit.lean -DwarningAsError=true
```

These checks are local. The coordinator handles the full Lake and
Comparator checks.
