# 构建与恢复

把本目录中的受版本控制文件复制到独立目录即可。`lean-toolchain` 固定 Lean `v4.37.0-rc1`。`lake-manifest.json` 固定题面依赖 `constructive-qft--comparator` 的提交 `3cb1ac6f220125060ea5463d13f57245c1469758` 及 `lean/` 子目录，以及 mathlib 提交 `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` 和它的传递依赖。

在本目录中，使用已安装的 Elan 执行：

```sh
elan toolchain install leanprover/lean4:v4.37.0-rc1
lake exe cache get
lake build
```

Lake 会按锁文件获取依赖。`lake exe cache get` 下载 mathlib 的预编译文件，也可直接运行 `lake build` 从源码构建。锁文件丢失时，可用 `lake --keep-toolchain update` 重新生成。

## 增量构建

`NonzeroQFT` 和 `NonGaussianQFT` 是同一包的两个默认目标，模块导入关系决定重编范围。修改单个引理时可单独构建所在模块，通过后再检查上层，最后运行全包构建。Lake 在这些步骤间复用模块产物。

```sh
lake build NonGaussianQFT.Current.Fourth
lake build NonGaussianQFT.Growth
lake build NonGaussianQFT.Challenge
lake build
```

命题 A 用 `comparator.json`。命题 B 用 `comparator-b.json`。辅助命题用 `comparator-marginal.json`。完整核验命令见 [A](README.md#核验) 和 [B](NONGAUSSIAN.md#核验)。

## 共享缓存

如果本机的题面仓库已通过 `.lake/package-overrides.json` 指向与锁文件版本一致的共享 mathlib 和依赖，可从本目录复制该配置再构建。用题面仓库的实际路径替换 `<comparator-checkout>`。

```sh
mkdir -p .lake
cp '<comparator-checkout>/lean/.lake/package-overrides.json' .lake/package-overrides.json
lake build
```

此配置仅包含本机依赖路径。恢复到另一台机器时可按可用的共享缓存重建配置，或在新目录中直接按锁文件构建。

## 移植代码

命题 B 与 A 共用 `lean-toolchain` 和 `lake-manifest.json`。新增的四个 DSS 模块取自 [openai/math](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Probability/Ising)，已在 [Deletion](NonGaussianQFT/Deletion/) 内按本工程工具链适配。它们与 B 的其他模块一起从源码编译，无需额外的 Lake 包。具体文件对应和授权见[来源](vendor/openai-math/ORIGIN)及 [Apache-2.0 许可证](vendor/openai-math/LICENSE)。

Hermite 展开所依赖的九个上游模块已纳入本地 Lake 库 `GaussianFieldHermite`，其源码、固定提交与 Apache-2.0 许可证随包分发。Hankel 谱表示、积分正性与角条带粘合还移植或推广了 Qiu 的证明，对应模块内保留来源及修改说明。[Hermite 来源](vendor/gaussian-field/ORIGIN) · [Qiu 来源](vendor/rp-rotation/ORIGIN) · [CC BY 4.0](vendor/rp-rotation/LICENSE)

`DouglasBochner` 包含有限维实内积空间上的 Bochner 表示定理，`Hilbert6Spectral` 包含无界自伴算子的谱表示与 Borel 函数演算。两者均随包提供固定版本的必要源码和 Apache-2.0 许可证。Yukawa 横向变换的标量 Laplace 积分移植自 OSforGFF；其作者、版本及修改记录在模块开头。[Bochner 来源](vendor/bochner/ORIGIN) · [Hilbert6 来源](vendor/hilbert6/ORIGIN.md) · [Laplace 积分](NonzeroQFT/SpectralYukawaLaplace.lean) · [OSforGFF 许可证](vendor/osforgff/LICENSE)

`AtlasIsing` 是本地 Lake 库。它使用固定版本 Atlas 的有限 Ising 模型、热力学极限和周期格上定量红外估计。其源码针对本工程的 Lean 和 mathlib 移植。恢复工程时直接编译包内的 `Code.*` 模块即可。原始文件的上游路径和校验和见[Atlas 来源](vendor/atlas/ORIGIN)，原项目许可证及前言随包保存。[许可证](vendor/atlas/LICENSE)
