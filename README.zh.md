# 平面点集中的空凸多边形

[English](README.md)

Shadi Wang 的两篇数学论文、它们的 [Lean 4](https://lean-lang.org) 形式化证明，以及全部程序和数据。

设 P 是平面上的有限点集，任何三点不共线。P 的一个 *k-洞*（空凸 k 边形）是 P 中处于凸位置的 k 个点，它们的凸包里没有 P 的其他点。

| 论文 | 主要结果 |
|---|---|
| [Planar point sets with fewer empty convex polygons](upper-bounds/paper/kholes.pdf)，22 页 | 对所有充分大的 n，存在 n 个点，同时满足：3-洞不超过 1.6015n²，4-洞不超过 1.8923n²，5-洞不超过 0.9801n²，6-洞不超过 0.1894n²，并且没有更大的洞。此前最好的常数是 1.6196、1.9397、1.0207、0.2006（Bárány 和 Valtr，2004）。正方形网格的任何小扰动至少有 (1.43 − o(1))n² 个 3-洞。 |
| [Many empty pentagons and hexagons in point sets of small spread](small-spread/paper/spread.pdf)，12 页 | 设 n ≥ 30 个点的最大距离与最小距离之比为 Δ，则 5-洞和 6-洞都至少有 c·n³/Δ² 个。特别地，Δ = O(√n) 时有平方多个。 |

## 谁核对过

**没有人核对过。** 论文、证明和程序由大语言模型在 2026 年 12 月生成。作者发起了这个项目并定下目标，但没有核对过证明，也没有别人审阅过。论文没有经过同行评审。

所以，能依靠的是计算机可以检查的部分。形式化证明不需要相信谁：任何人都可以运行 Lean 检查，要读的只有定理的陈述和其中用到的定义。

## 在 Lean 里验证了什么

| 结果 | Lean 定理 | 假设 |
|---|---|---|
| **四个上界** 1.6015、1.8923、0.9801、0.1894 | [`Planar.theorem_1`](upper-bounds/lean/KHoles/Main.lean) | 无 |
| 同一结论，常数是论文里的 c₃、…、c₆ | [`Planar.main_theorem`](upper-bounds/lean/KHoles/Main.lean) | 无 |
| 距离比为 Δ 的点集，**5-洞的下界** | [`Spread.theorem_1_pentagons`](small-spread/lean/Spread/Theorem1.lean) | 无 |
| 距离比为 Δ 的点集，**6-洞的下界** | [`Spread.theorem_1`](small-spread/lean/Spread/Theorem1.lean) | 30 个点必有 6-洞 |
| 大的稠密点集至少有 (1+ε)n² 个 3-洞、(1/2+ε)n² 个 4-洞 | [`Spread.corollary_2b`](small-spread/lean/Spread/Identities.lean) | 无 |
| 存在只有 O(n²) 个 k-洞、没有 7-洞的稠密点集 | [`Planar.dense_upper`](upper-bounds/lean/KHoles/Dense.lean) | 无 |
| 第二篇论文其余带编号的结论 | 见[对照表](small-spread/lean/README.md)（英文） | 见对照表 |
| Harborth 定理：10 个点必有 5-洞 | [`Spread.harborth`](small-spread/lean/Spread/Harborth.lean) | 无 |
| 关于 3-洞和 4-洞个数的 García 恒等式 | [`Spread.garcia₃`、`Spread.garcia₄`](small-spread/lean/Spread/Identities.lean) | 无 |

"无"的意思是：只用到 Lean 的三条标准公理。关于 30 个点的假设是 [Heule 和 Scheucher](https://doi.org/10.1007/978-3-031-57246-3_5) 的定理，已由 [Subercaseaux 等人](https://doi.org/10.4230/LIPIcs.ITP.2024.35)形式化验证。

全部证明都通过了两种检查：Lean 的内核从空环境重放，以及用 Rust 另外写的独立检查器 `nanoda`。

## 没有在 Lean 里验证的

- **第一篇论文的定理 2**，也就是扰动网格的下界 1.43。它的证明依靠计算机计算，由两套互不共用代码的程序各算一遍，结果完全相同，见 [upper-bounds/programs](upper-bounds/programs/README.txt)。
- **第一篇论文定理 1 中显式点集 P_m 的渐近公式** X_k(P_m) = c_k m⁴ + o(m⁴)。四个上界不依赖它：形式化证明用的是稍有不同的点集。
- 第二篇论文引用的定理：30 个点必有 6-洞，以及三种以上颜色时单色三角形的存在性。
- 两篇论文末尾的说明。

前两项的证明由语言模型逐行重推过，并做过数值检验，没有发现错误，但这不如形式化验证可靠。第三项的定理引自已发表的论文。

结果是不是新的，计算机也无法检查；文献查到 2026-12-23 为止。

## 怎样检查形式化证明

安装 [elan](https://github.com/leanprover/elan)，然后在 `upper-bounds/lean` 和 `small-spread/lean` 里分别运行：

    lake exe cache get              # 下载编译好的数学库 Mathlib，有几 GB
    lake build                      # 编译全部证明，几分钟
    lake env lean Axioms.lean       # 列出各定理依赖的公理
    bash recheck.sh                 # 用两种检查器再查一遍

那里的 README（英文）列出了全部定理，以及需要读的定义。

## 文件夹

| 文件夹 | 内容 |
|---|---|
| `upper-bounds/paper` | 第一篇论文：PDF 和 LaTeX 源文件 |
| `upper-bounds/lean` | 它的 Lean 工程，59 个文件 |
| `upper-bounds/programs` | 定理 2 的两套程序、定理 1 的检验程序和算好的表 |
| `small-spread/paper` | 第二篇论文：PDF 和 LaTeX 源文件 |
| `small-spread/lean` | 它的 Lean 工程，19 个文件 |
| `small-spread/tests` | 数值检验程序 |
| `lax` | 两篇论文和证明，改成 [Lax Lean Archive](https://laxarchive.org) 的格式（Lean v4.33.0）；只有这个文件夹带许可证，见 [lax/README.md](lax/README.md) |
