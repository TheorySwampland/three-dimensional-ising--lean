# Ward 展开的二次速度项

[五项消去](Cancellation.lean)的 `exists_cancellation` 给每组紧支磁测试和速度场选取共同半径 $R$、测试界 $M$。在半径 $2R$ 的观测域上，旋转、带增益的膨胀、平移、二次速度和余项都在先格距趋零再格胞宽度趋零的次序下消失。该入口接收磁场见证及 [RawLocal](../../Affine/Locality/Velocity.lean) 的逐掩膜估计。对称无迹项需要单独的仿射比较。

* [反演奇性](Parity.lean)以任意中心为原点平移截断盒，同时反演自旋位置、速度和增益。由奇数格宽下的原格重标记可知噪声积分后的单元在中心反演下为奇，在全场翻号下为偶。[单镜估计](../../Affine/Exchange/Gain.lean)因此多给一次半径比，允许在任意外部磁测试上使用。
* [二次速度斜率](Slope.lean)由二阶导数的双线性直接估计。[高阶余项](Remainder.lean)先对梯度作一阶带余量展开，再把余量用作原函数三次余项的 Lipschitz 界。两个速度均保留原格分母 $a$。
* [全域延拓](Extension.lean)按整数坐标截到半径 $2R/a$ 的盒，原观测域及所有格胞中心上的取值不变。[局部比较](Crop.lean)在内区调用逐掩膜缩域，在外区调用远离支撑的估计。[支撑证明](Support.lean)保留了处在外圈的中心所看到的原位移。该处截断实验为零，整域实验仍须估计。
* [尾差](Tail.lean)对每个 $0<ω<1$ 把截断半径取为 $s h^{-ω}$，逐掩膜幂次取 $5/ω$，得到单中心均方根误差至多 $h^4$。这包括可能越出观测域的最后一层中心。[磁腿恢复](../Remainder/Recovery.lean)和[格胞求和](../Remainder/Grid.lean)合并为[两种 Taylor 余项的消去](../Remainder/Main.lean)。

[公理检查](Verify.lean)覆盖反演奇性、奇增益、两种速度斜率、两种尾差和五项消去，共七条声明，均只依赖 `propext`、`Classical.choice`、`Quot.sound`。从本单元的 `output/` 运行 `./check StressTensor/Ward/Quadratic/Verify.lean` 即可核查。
