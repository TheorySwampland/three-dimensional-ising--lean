# 构建与恢复

把本目录中的受版本控制文件复制到独立目录即可。`lean-toolchain` 固定 Lean `v4.37.0-rc1`。`lake-manifest.json` 固定题面依赖 `constructive-qft-comparator` 的提交 `3cb1ac6f220125060ea5463d13f57245c1469758` 及 `lean/` 子目录，以及 mathlib 提交 `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` 和它的传递依赖。

在本目录中，使用已安装的 Elan 执行：

```sh
elan toolchain install leanprover/lean4:v4.37.0-rc1
lake exe cache get
lake build
```

Lake 会按锁文件获取依赖。`lake exe cache get` 下载 mathlib 的预编译文件，也可直接运行 `lake build` 从源码构建。锁文件丢失时，可用 `lake --keep-toolchain update` 重新生成。

## 共享缓存

如果本机的题面仓库已通过 `.lake/package-overrides.json` 指向与锁文件版本一致的共享 mathlib 和依赖，可从本目录复制该配置再构建。用题面仓库的实际路径替换 `<comparator-checkout>`。

```sh
mkdir -p .lake
cp '<comparator-checkout>/lean/.lake/package-overrides.json' .lake/package-overrides.json
lake build
```

此配置仅包含本机依赖路径。恢复到另一台机器时可按可用的共享缓存重建配置，或在新目录中直接按锁文件构建。

## 移植代码

Hermite 展开所依赖的九个上游模块已纳入本地 Lake 库 `GaussianFieldHermite`，其源码、固定提交与 Apache-2.0 许可证随包分发。Hankel 谱表示及角条带粘合还移植或推广了 Qiu 的三段证明，对应模块内保留来源及修改说明。[Hermite 来源](vendor/gaussian-field/ORIGIN) · [Qiu 来源](vendor/rp-rotation/ORIGIN) · [CC BY 4.0](vendor/rp-rotation/LICENSE)
