# 输入版本

## 当前题面

[t1hr 的 v2 独立包](stress-v2.zip)和[八个源文件清单](v2.sha256)固定两条目标。压缩包 SHA-256 为 `4812d3b2d7fe496636f74748970e6836570e1acdf47da839a329f28ba89e4b14`，清单 SHA-256 为 `b2dc1fd48d8e10c747c25c95876d36341d9f6d8d33c539eea04392bbf34eb9ec`。声明指纹见[入口](../ENTRY.md)，分别对应 `LatticeRealization` 和 `TwoPointCoefficient`。Comparator 工作树含交接时尚未入 HEAD 的上游文件，复原按包内校验值核对。

* [现行声明](https://github.com/ACACIA0047/constructive-qft--comparator/blob/main/QFTModel/Ising3D/QuantumFieldTheory/StressTensor/Challenge.lean)、[强版定义](https://github.com/ACACIA0047/constructive-qft--comparator/blob/main/QFTModel/Ising3D/QuantumFieldTheory/StressTensor/Definition.lean)与[测量定义](https://github.com/ACACIA0047/constructive-qft--comparator/blob/main/QFTModel/Ising3D/QuantumFieldTheory/StressTensor/Definition/Measurement.lean)供对照。复核原解答时使用上方 v2 独立包中的定义。
* [v1 独立包](stress-be72ea4259abe2bd.zip)及[七源清单](comparator.sha256)保留供比对。校验值分别为 `90fe90354c24164369fdc3d3b4b910da73ff6ad411965f09a32ed5b369468fbe` 与 `32dcb195a932ef879a81756effef43d7ca2bfb638cc63dcad2c0b27e80b4a941`。v2 增加原格读数声明和测量定义，原强版指纹和六个定义文件均未改变。

## 数学材料

* `research-atlas-cache` 的 `6f31ddc8b41d68fecc8bc018c8f0ab8fb44ba1b9`，见[首选主定理 W、T 和原格公式 C](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261215-stress-under-e/ATTEMPT.md)和[接合推导](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261215-stress-under-e/argument.md)。额外 OPE、TTT 结构、一般唯一性和两应力碰撞不在题面内。
* [应力张量 v5](https://github.com/ACACIA0047/research-release/blob/main/manuscript/three-dimensional-ising/stress-tensor/v5/en/paper.tex#L569-L608) 的 (14)、(15) 固定归一化，读取时 `research-release` 为 `50b8827de6223b072a0e650f6c3ca3da1c241a29`。应力磁磁三点系数为 $-3\Delta/(8\pi)$。
* [磁场见证](https://github.com/ACACIA0047/constructive-qft--comparator/blob/86c37d4bbe2adeb91b4643b18e1caff113115bd5/QFTModel/Ising3D/QuantumFieldTheory/ScaleAndConformalCovariance/Challenge.lean#L19-L23)按四项合取使用。私有解答仓读取时为 `e2cfbd7a68e1e63e164ab37869d37ebf41ce73d9`。

## 证明依赖

v2 压缩包给出两条题面的本地定义闭包。复用 UniqueCFT 的证明时还使用分离磁核的已有引理与归一化磁场的定义，两项均与[原唯一 CFT 单元冻结清单](../../unique-cft-lean/input/comparator.sha256)一致。Ising I 还引用原格自旋二点和四次累积量的统计力学定义。见[三个证明依赖的校验值](dependency.sha256)。强版的四项前提由题面给定，解答不导入 `exists_unique_cft_limit` 的挑战或解答声明。上游目录均只读核对。
