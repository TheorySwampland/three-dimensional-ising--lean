# Ising I

本单元从三维临界 Ising 自由态的磁化场出发，在一般正确定性归一化下构造非零、非高斯的欧氏场和同一场的 Wightman 重建。

* [Lean 入口](output/IsingI.lean)与[命题对照](output/README.md)给出A₁、A₁′、A₂ 与 B₁、B₁′、B₂ 及三条统计力学估计。
* [一般归一化](output/IsingI/Definition.lean)固定格距、乘子、场律和重建。任给极限的量词保留了给定的原列。唯一性只针对同一场律的重建。
* [共同格距列](output/IsingI/CommonUnits.lean)说明每个方差探针对欧氏场与重建的影响。[新旧命题的等价性](output/IsingI/UnitEquivalence.lean)逐条固定同一格距列。
* [格点证明](output/IsingI/Bubble.lean)给出全尺度平方泡界。[四窗下界](output/IsingI/Gap.lean)和[全构型比较](output/IsingI/Shape.lean)分别从该界导出。
* [核验入口](output/Verify.lean)检查导入和公理。[Comparator 配置](output/comparator.json)对照现有方差归一化题面和附属题面，题面只在[参考模块](output/Reference.lean)中导入。
* [内核重放](work/verification/kernel.log)覆盖一般归一化与同列换单位。[公理检查](work/verification/axioms.log)和[旧题面兼容性报告](work/verification/comparator.json)分别列出核验范围。`work/` 不作为证明依赖。

本单元不主张全格距极限存在或不同子列极限相同，不涉及算符场或散射理论。
