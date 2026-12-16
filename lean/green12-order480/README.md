# Green #12：群阶不超过 480 的情形

此包冻结一个**部分结果**，不是 Green #12 的完整解答，也不主张优先权。原题：Ben Green, *Open Problems*, 第 12 题（[Oxford PDF，第 9 页](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9)）。

设 G 为任意有限阿贝尔群，N = |G|，A ⊆ G，m = |A|。令 L 为满足以下 15 条约束的有标号十元组数，坐标允许重复：

    xᵢ + yᵢ ∈ A，xᵢ + yᵢ₊₁ ∈ A，xᵢ + yᵢ₊₂ ∈ A，   i ∈ ℤ/5ℤ。

在 N ≤ 480 的假设下，对所有 A 推出 m¹⁵ ≤ N⁵L。包括空集，无额外密度假设。N > 480 时，本包仍覆盖密度至少 1/7 的情形。

## 核对定理

入口是 `formal/G12/Final480.lean` 中的 `G12.green12_order_480`。其结论直接用两个 `Fin 5 → G`、十五个成员关系和自然数基数写成，不要求读者接受任何自造的计数定义。Lean 中 `Fin 5` 的加法自动模 5。`formal/Audit.lean` 再以独立的同型陈述调用该定理，输出依赖公理。

- Lean 4.30.0，发行版 commit `d024af099ca4bf2c86f649261ebf59565dc8c622`。
- Mathlib 4.30.0；`formal/dependencies.sha256` 锁定 Mathlib 与八个传递依赖的 GitHub 源码归档。Mathlib 的 lake-manifest.json 决定各依赖 commit。
- 闭合定理预期只依赖 `propext`、`Classical.choice`、`Quot.sound`，不使用 `sorry`、自定义公理或原生判定。
- `SHA256SUMS` 校验交付包文件，不涵盖之后下载的工具链与缓存。包中没有第三方库、.olean 编译结果、网络凭证或浏览记录。

## 重建

在 Linux 或 WSL 中安装 Lean 4.30.0（含 Lake），准备 Bash、Python 3、curl、tar、sha256sum、C 编译器和足够磁盘空间。解压后进入包含本 README 的目录，在空白解压目录内运行：

```sh
bash check.sh
```

脚本先对本包逐文件验哈希，构建本项目的 Std 部分；随后从 GitHub 获取校验过的 Mathlib 和依赖源归档，使用 Mathlib 官方缓存加速依赖编译，最后从源码构建本项目并运行 `Audit.lean`。首次运行需要联网。项目本身没有预编译对象。若 GitHub 更换压缩归档导致哈希校验失败，请先独立核对源码及 commit，不要跳过校验。重建之后可在 `formal/` 内单独运行：

```sh
lake build G12
lake env lean Audit.lean
```

## 证明路线

先分 7m ≥ N 和 7m ≤ N。前者走下方密度 1/7 的论证；后者中空集单独处理，其余情形在 `Local480` 中利用局部矩阵的一行一列均为最大值，强化四圈计数，再用 `Upper` 和 `Moment480` 的五次迹及切线界收束。参阅 `LocalBound.md`。

### 密度至少 1/7 的分支

1. `Cyclic`、`Count` 将原计数转化为第 5 次迹；`Swap` 构造带权转移矩阵。以 f = N·1_A/m 归一化后，f 的均值为 1，且 0 ≤ f ≤ 7。
2. `Close` 用非平凡 Fourier 系数的四次矩 x 分两支。它证明更一般的 `G12.Finite.seventh`，作用于所有满足上述条件的实值权函数。
3. x ≥ 21/200 时，`Rect`、`BigTrace`、`Large`、`Bridge` 依次给出矩形正性、局部四圈下界、五次迹不等式与标量切线修正。
4. x ≤ 21/200 时，`GramFinite`、`Swap`、`Spectral` 以交换反对称项构造负谱上界。`Words`、`Block` 直接证明这里需要的特殊分块五次迹估计。`Cross`、`CrossPower` 处理首块和交叉块，`TraceMix`、`Projection`、`QBase`、`QConnect` 控制余块，`Small` 收束常数；两支都有明确的 Lean 证明。
5. `verify/` 是辅助的纯 Lean Std 数学文件，含标量算术、不依赖矩阵的重排与验证小例。这里不需要运行不可信的搜索程序；有限样本也没有用作一般定理的依据。

本包只验证数学蕴含。学术新颖性、引用范围及投稿资格需另行核查。

本次归档的 `Build.txt` 记录项目在空白本地编译目录中的源码重建（复用 Mathlib 依赖缓存）；`Audit.txt` 是后续运行 `lake env lean Audit.lean` 的原始输出。
