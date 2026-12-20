# 半群同余网：勘误与证明补充

本文档随 Lean 4 证明发布，按数学影响而非原稿顺序排列。位置采用章节、命题内容和 原稿 LaTeX 源行；不依赖某一版 PDF 的页码。更多定位见[逐项对照表](Coverage.md)。本勘误使用 **GPT-6.3 Astra** 辅助整理。

**主定理的状态。** 在满足同余条件的弱型 A 半群上，从泛同余出发的 min-网具有[仓库首页](README.md)所述的最小好同余刻画。证明见 [`ThesisAudit.min_network`](ThesisAudit/MainTheorem.lean)。该定理没有要求读者假定下述错误的全区间断言、像内正则性或一般好同余判据。对任意好 P 同余起步的推广，P 取下文全称定义。K 是证明中的辅助条件，并非额外施加在主定理起点上的假设。

记 $`E=E(S)`$，$`\gamma_1=\gamma_t`$，$`\gamma_2=(\gamma_t)_k`$，$`\gamma_3=((\gamma_t)_k)_t`$。所有最小、最大均以关系包含为序。以下矩阵单位用通常矩阵乘法。

## 一、需要修改的命题或假设

### 1. P 的量词顺序（第五章，18 行）

令 $`P_n(\rho)`$ 表示对所有 $`y\in S`$，若 $`y^{n+1}\rho y^n`$ 则 $`y^2\rho y`$。定义好同余 $`\rho`$ 为 P 同余，当且仅当对所有 $`n\ge1`$ 都有 $`P_n(\rho)`$。

**等价的存在式**是先选定一个统一的 $`n\ge2`$，再对所有 $`y`$ 要求上述蕴含。与幂等元交换的版本也取相同的量词顺序。若允许 $`n=1`$，存在式可因蕴含两侧相同而自动为真；即使排除 1，逐元素选指数也不是这里验证的陈述。取恒等同余和 $`y=E_{12}`$，有 $`y^3=y^2=0`$ 而 $`y^2\ne y`$。

统一指数能用于另一个元素，这是证明的关键。若幂从最早第 $`r\ge2`$ 项起稳定，取 $`z=y^{r-1}`$，则 $`z^3=z^2=y^r`$。对 $`z`$ 用指数 2 的检验便与最早性矛盾。在商半群上应用即可。另在由 $`Q_n`$ 或 $`R_n`$ 推出 P 时，取 $`x=y`$ 得到的前提是 $`y^{n+2}\rho y^{n+1}`$，不是 $`y^{n+1}\rho y^n`$。

证据：[四条件等价](ThesisAudit/PEquivalence.lean) · [统一指数归约](ThesisAudit/PowerRepair.lean) · [有限反例](ThesisAudit/MatrixUnits.lean)

### 2. K 必须要求与所有幂等元交换（第五章，357、369 行）

对 P 同余 $`\delta`$，修订后的 K 为：对所有 $`x,y\in S`$ 和正整数 $`n`$，

```math
xy^{n+1}=xy^n,\quad x\delta y\quad\Longrightarrow\quad \forall e\in E,\ ey=ye.
```

原稿的“存在”不足以推出中心化。在有幺元的例子中总可选幺元，但 $`E_{11}`$ 与 $`E_{12}`$ 不交换。引理中吸收见证的等式应为 $`ea=e`$，不是 $`ea=a`$。商上所需的全称 K 可由 R 与幂等元提升推出。

证据：[k_gap](ThesisAudit/MatrixUnits.lean) · [N 的刻画](ThesisAudit/KFamily.lean) · [商上 K](ThesisAudit/QuotientK.lean)

### 3. 两个全区间推论不成立（第五章，321、896 行）

原稿把两个相邻区间的结论推广为整个区间。偏序中与中间节点不可比的元素没有被覆盖。

**替代陈述：** 对好同余 $`\rho\subseteq\gamma`$，若 $`\rho`$ 与 $`\gamma_1`$ 可比，则 $`\gamma_2\subseteq\rho`$ 足以推出 Q；同样，$`\gamma_3\subseteq\rho`$ 足以推出 R。可比性是此处的充分条件，不声称是必要条件。

**反例。** 取七元素集 $`\lbrace 1,E_{11},E_{12},E_{21},E_{22},z_0,z_1\rbrace`$。把两个 $`z`$ 投影为零，其他元素照常相乘；若投影乘积为零，返回 $`z_{(g(x)+g(y))\bmod 2}`$，其中 $`g`$ 在 $`z_1,E_{12},E_{21}`$ 上为 1，其他处为 0。取 $`\gamma=\omega`$，令 $`\rho`$ 仅合并两个 $`z`$。它是好同余，位于两个声称的区间内，却与 $`\gamma_1`$ 不可比。取 $`x=z_0,y=E_{12},e=E_{11}`$，在商中 $`xy^2=xy`$，但 $`y^2\ne y`$ 且 $`ey\ne ye`$，故连 $`Q_1,R_1`$ 也失败。

证据：[counterexample、incomparable](ThesisAudit/FullIntervalExample.lean) · [Q 区间](ThesisAudit/QIntervals.lean) · [R 区间](ThesisAudit/RInterval.lean)

### 4. 好同余判据不可直接用于所有 r-宽大半群（第二章，297 行）

仅测试原半群的幂等元，可能遗漏商中的新幂等元。将原稿判据限定在满足同余条件的弱型 A 半群上。一般情形应使用商上广义格林关系的定义。

反例为另加单位元的有序对半群，元素为 $`(0,n)`$（$`n\ge0`$）和 $`(1,n)`$（$`n\ge1`$），乘法为 $`(i,n)(j,m)=(i,n+m)`$。按第一坐标取商，单位元独立成类。$`(1,1)`$ 所在的商类是幂等元却没有幂等代表。它左固定自身而不左固定商幺元，破坏了原来的波浪 R 关系。

证据：[一般版本的反例](ThesisAudit/NewIdempotent.lean) · [主线范围的证明](ThesisAudit/GoodCriterion.lean)

### 5. 支撑限制与幂等连接的范围（第二章，350 行；第三章，226、287 行）

应明列同余条件，或在对应证明中明确使用 $`(ea)^{+}=ea^{+}`$。单射性要对每个 $`a`$ 成立，并限于两个主理想。四元半群 $`\lbrace 0,I,E_{11},E_{21}\rbrace`$ 满足裸弱型 A 条件，但取 $`e=E_{11},a=E_{21}`$ 时，$`(ea)^{+}=0`$ 而 $`ea^{+}=e`$。对应主理想大小不同，不能双射。

证据：[WeakFour](ThesisAudit/WeakFour.lean) · [修订后的等价性](ThesisAudit/IdempotentConnection.lean)

## 二、结论保留，但证明需要替换或补足

### 6. 表示的第二坐标和像内正则性（第三章，308–478 行）

在幂等元半格上使用 $`\rho_a(x)=(xa)^{\ast}`$ 和 $`\lambda_a(x)=(ax)^{+}`$。按通常函数复合，$`\rho_{ab}=\rho_b\circ\rho_a`$，$`\lambda_{ab}=\lambda_a\circ\lambda_b`$。部分映射须注明主理想定义域，不能把两个坐标写成同一公式。

即使修正坐标，也不能仅从环境变换半群中存在逆元推出像中正则。取 $`S=\lbrace 0,I,E_{11},E_{12},E_{22}\rbrace`$ 和 $`b=E_{12}`$，对每个 $`t\in S`$ 都有 $`\xi(btb)\ne\xi(b)`$。因此删去该论证。改从两个作用的相等关系构造 $`\mu`$，证明它是包含在混合 H 关系中的最大同余，再直接检验它在商上保持两种广义格林关系。

证据：[表示与反例](ThesisAudit/RepresentationAudit.lean) · [定义域](ThesisAudit/PartialAction.lean) · [最大性](ThesisAudit/MuCongruence.lean) · [好性](ThesisAudit/MuGood.lean)

### 7. 最小同核好同余的存在性（第四章，221–290 行）

候选非空不能保证最小元存在。好同余对交封闭，且对好同余 $`\sigma`$，有 $`a\in\ker\sigma`$ 当且仅当 $`a\sigma a^{\ast}`$。同一个 $`a^{\ast}`$ 因而见证全部同核好同余之交仍有相同的核。

生成关系 $`\tau_N`$ 用“存在乘子和生成元给出该元素对”表述。乘子允许在 $`S^1`$ 内，正规性只对 $`S`$ 量化时，用目标元素的局部支撑补足空缺乘子。传递闭包 $`\lambda_N`$ 是**包含该生成关系的最小同余**，并非一般意义下最小的同核普通同余。对 $`N=\ker\rho`$，包含它的最小好同余是 $`\rho_k`$。

证据：[交与共同见证](ThesisAudit/KernelMeet.lean) · [传递闭包](ThesisAudit/TauClosure.lean) · [闭包等式](ThesisAudit/KernelClosure.lean)

### 8. 最小 Q、R 的比较方向（第五章，229、840、863 行）

证明最小 Q 时，对任意候选 $`B`$ 考虑 $`B\cap\gamma_1`$，证明交与 $`\gamma_1`$ 同核，而不是预设最小元。证明最小 R 时，令 $`\theta`$ 为所有好 R 同余的交；与它同迹的好 Q 见证是从商拉回的 $`\rho`$，不是 $`\gamma_3`$。正确的比较链为

```math
\operatorname{tr}\theta\subseteq\operatorname{tr}\gamma_3=\operatorname{tr}\gamma_2\subseteq\operatorname{tr}\rho=\operatorname{tr}\theta.
```

由同迹最小性得到 $`\gamma_3\subseteq\theta`$。固定指数与全称 R 的转换不能由最小性倒推；在 $`\beta\subseteq\gamma`$ 下可通过将前缀 $`x`$ 替换为 $`xy`$ 逐次移动指数。

证据：[Q](ThesisAudit/QCondition.lean) · [拉回](ThesisAudit/PullbackR.lean) · [R](ThesisAudit/FinalR.lean) · [指数移动](ThesisAudit/IndexShift.lean)

### 9. 好性与最小性的区别（第五章及总结）

若 $`\rho\subseteq\gamma_1`$ 且同核，推出 Q 不需要额外要求 $`\rho`$ 是好同余。但改变最小化的比较范围可能改变答案。取 $`S=\lbrace 0,E_{11},E_{22},c=E_{12}\rbrace`$、$`\gamma=\omega`$，最小普通 Q、R 同余均只合并 $`0,c`$，而最小好 Q、R 同余均为泛同余。这里是“可能不同”，不是“总是不同”。模型取自 El-Qallali, *A network of congruences on an ample semigroup*，例 3.14；此处按本文的混合关系独立核验。

证据：[同核判据](ThesisAudit/ChapterFiveAudit.lean) · [四元模型](ThesisAudit/Example314.lean) · [严格差异](ThesisAudit/OrdinaryMin.lean)

## 三、符号、行文与图示

| 位置 | 修订 |
|---|---|
| 英文摘要 | 正规子半群用 *normal subsemigroup*，不是 *regular subsemigroup*。 |
| 引言 132、151 行 | 幂等提升的见证取自 $`E(S)`$，不只是 $`S`$。所引 Petrich–Reilly 论文对应 1982 年。 |
| 第二章 | 子半群明列非空；普通格林关系乘子在 $`S^1`$ 中；核定义用存在与合取。Green 年份统一为 1951 年。 |
| 第二章公理 (i) | 第二个重复项改为 $`e^2=e\Rightarrow e=e^{+}`$。此式可从其余假设推出，[不改变公理体系](ThesisAudit/NineAxioms.lean)。 |
| 第三章 | 中心化子幂性质限正整数；混合 H 类中**至多**有一个幂等元，并非每类都有。 |
| 第四章 150 行 | 核判据中的 $`\gamma`$ 改回同一个 $`\rho`$，左右见证分别满足 $`ae=e`$、$`fa=f`$。 |
| 第五章 450、668 行 | 对生成关系先证明左右相容，不预设其传递；自关联 R 引理结论用 $`\gamma`$。 |
| 第五章 912 行及网图 | $`\ker\alpha_i=\ker\beta_{i+1}`$，$`\operatorname{tr}\beta_i=\operatorname{tr}\alpha_{i+1}`$。并集指标统一，图中边不表示严格下降。 |
| 总结与展望 | 中心化本身不允许消去幂等元，须另证其左固定相应元素。展望第 (5) 项改为 $`(aef)^{+}=(ae)^{+}(af)^{+}`$。见 [SummaryAudit](ThesisAudit/SummaryAudit.lean)。 |

本勘误区分原稿中的反例、可修复的证明缺口及文字问题。反例只否定对应的精确陈述；对论文的评价不自动延伸到它引用的其他文献。
