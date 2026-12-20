# Min-networks of good congruences in Lean 4

满足同余条件的弱型 A 半群上 min-网主定理的 Lean 4 形式化证明与勘误。**不依赖 Mathlib。**

**[主定理](ThesisAudit/MainTheorem.lean) · [验证入口](Verify.lean) · [勘误](ERRATA.md) · [逐项对照表](Coverage.md)**

This repository proves the min-network theorem for weakly type A semigroups satisfying the congruence condition. It uses the mixed Green relations $`\mathcal{L}^{\ast}`$ and $`\widetilde{\mathcal{R}}`$. The proof applies to the precise definitions below, not to every statement in the original thesis. See [errata](ERRATA.md) for corrected quantifiers, alternative proofs and counterexamples.

## 独立复核 / Reproduce

安装 Lean 工具链管理器 elan 后，在项目根目录运行：

```sh
lake build
lake env lean Verify.lean
```

`lean-toolchain` 固定为 Lean 4.29.0。首次运行若本机没有该版本，需联网安装工具链。第一条命令编译证明和反例；第二条打印主定理的实际类型及传递公理依赖。无需下载论文、外部数学库或任何预编译文件。

核对 `ThesisAudit.min_network` 的依赖，应只有 `propext`、`Classical.choice`、`Quot.sound`，不含 `sorryAx`。请同时检查命题类型和定义：公理清单本身不能证明形式化命题与自然语言完全一致。

## 定理陈述

设 $`S`$ 为半群，幂等元两两交换，每个 $`\mathcal{L}^{\ast}`$ 类和 $`\widetilde{\mathcal{R}}`$ 类都有幂等元，且 $`\widetilde{\mathcal{R}}`$ 左相容。以 $`a^{\ast},a^{+}`$ 分别记相应幂等元。对每个幂等元 $`e`$，要求

```math
ea=a(ea)^{\ast},\qquad ae=(ae)^{+}a.
```

好同余指自然商映射保持上述两种广义格林关系。按关系包含排序，$`t`$ 和 $`k`$ 分别取同迹、同核的最小好同余；迹是同余在幂等元集上的限制，核是与某个幂等元同余的元素集。

从泛同余 $`\omega`$ 出发，定义

```math
\alpha_0=\beta_0=\omega,\qquad \alpha_{n+1}=(\beta_n)_t,\qquad \beta_{n+1}=(\alpha_n)_k.
```

对任意 $`n\ge0`$，两序列均由好 $`P`$-同余组成，且

- $`\alpha_{n+1}\subseteq\beta_n`$，二者同迹；$`\beta_{n+1}\subseteq\alpha_n`$，二者同核。
- 对每个固定正整数 $`r`$，$`\beta_{n+2}`$ 是与 $`\beta_n`$ 相联系的最小好 $`Q_r`$-同余，因此也是最小好 $`Q`$-同余。
- $`\alpha_{n+3}`$ 是与 $`\beta_n`$ 相联系的最小好 $`R`$-同余。这里 $`R`$ 要求所有正指数同时成立。

这里的包含不要求严格。一般起点可取任意好 $`P`$-同余，见 [MinNetwork.lean](ThesisAudit/MinNetwork.lean) 中的 `levels`、`edges`、`network_Q` 和 `network_R`。

### 符号与代码

对 $`r\ge1`$、$`x,y\in S`$，令 $`\gamma`$ 为参照同余，$`\rho`$ 为待检验同余。

| 条件 | 数学含义 | Lean 定义 |
|---|---|---|
| $`P`$ | 对所有 $`r,y`$，若 $`y^{r+1}\rho y^r`$，则 $`y^2\rho y`$ | [AllP](ThesisAudit/KernelPower.lean) |
| $`Q_r`$ | 若 $`xy^{r+1}\rho xy^r`$ 且 $`x\gamma y`$，则 $`y^2\rho y`$ | [Qn](ThesisAudit/QCondition.lean) |
| $`R_r`$ | 同上前提，结论为对每个幂等元 $`e`$ 有 $`ey\rho ye`$ | [Rn](ThesisAudit/QuotientK.lean) |

代码用 `j` 表示正指数 `j+1`，避免假定半群有幺元。注意 `Qn γ ρ j` 与 `Rn ρ γ j` 的参数顺序不同。好性是独立条件，不能从 `AllP` 自动推出。

## 阅读顺序

1. [GreenFoundation](ThesisAudit/GreenFoundation.lean) 和 [KernelMeet](ThesisAudit/KernelMeet.lean)：半群假设、好同余、商与核。
2. [TraceGreen](ThesisAudit/TraceGreen.lean)、[KernelClosure](ThesisAudit/KernelClosure.lean)：同迹、同核最小者。
3. [QIntegrated](ThesisAudit/QIntegrated.lean)、[MuGood](ThesisAudit/MuGood.lean)、[FinalR](ThesisAudit/FinalR.lean)：最小性、幂等分离与商上的拉回。
4. [MainTheorem](ThesisAudit/MainTheorem.lean)：泛同余起点的合并陈述。此入口只引入主证明所需模块；[ThesisAudit.lean](ThesisAudit.lean) 另汇总勘误、反例和独立核验。

`Coverage.md` 以原 LaTeX 章节文件名与行号定位，证据栏的短名可在 `ThesisAudit/` 下查找。原论文不随代码分发。

## AI 辅助 / AI assistance

形式化证明与勘误整理使用了 **GPT-6.3 Astra** 辅助。证明可由 Lean 4 独立检查。

**GPT-6.3 Astra** assisted with the formalization and errata. The proofs can be checked independently with Lean 4.
