# 式 (C) 的应力二点读数

[实际定义](https://github.com/ACACIA0047/constructive-qft--comparator/blob/main/QFTModel/Ising3D/QuantumFieldTheory/StressTensor/Definition/Measurement.lean)取 $J=P_1-P_2$，第三轴的两端沿 $0,ne_3$ 放置。由[同一应力的二点公式及其移动格点极限](https://github.com/ACACIA0047/constructive-qft--comparator/blob/main/QFTModel/Ising3D/QuantumFieldTheory/StressTensor/Definition/Normalization.lean)可得[原格读数 (2)](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261215-stress-under-e/argument.md#原格读数)的第一个极限，$n^6 A_n/\ell_D^2\to 2C$。若 $C>0$，则 $A_n$ 最终严格为正。

* [Pair.Basic](../output/StressTensor/Measurement/Pair/Basic.lean) 定义 $H=\operatorname{diag}(1,-1,0)$，并从逐配置模板推出 $H:B=-J/\ell_D$。同一引理可直接用于磁三点读数。
* [Pair](../output/StressTensor/Measurement/Pair.lean) 证明 $I_{e_3} H I_{e_3}=H$ 及 $H:H=2$。选取随任意正实格距移动的最近点，从全格距限制到 $a=1/n$，格点代表恰等于 $ne_3$。积分中的两个负号在每个格距抵消。
* 用 `StressTensor.Measurement.shear_limit hT.stressTwoPoint` 和 `StressTensor.Measurement.shear_eventually_pos hT.stressTwoPoint hC` 接入主证明。这里只用了已给的二点性质及第二个结论中的 $C>0$。本分支不证明局部应力存在。

## 核验

从 `output/` 依次执行下列命令，依赖已有的 `Template`、`Sampling` 和 Comparator 定义缓存。

```sh
./check StressTensor/Measurement/Pair/Basic.lean
./check StressTensor/Measurement/Pair.lean
```

两文件警告视为错误的单文件检查通过。`#print axioms` 对 `shear_at_spacing`、`shear_limit` 和 `shear_eventually_pos` 均仅列出 `propext`、`Classical.choice`、`Quot.sound`。
