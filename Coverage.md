# 数学陈述逐项核验表

原稿章节文件名仅供定位，不随本仓库分发。Lean 文件均位于 ThesisAudit/。行号指章节源码，证据为核验项目中的文件或声明名。定义为释义对照，不代表独立机器证明；已证以修订 P 与论文主线范围为准；修订指换证或改假设；勘误含措辞与下标；推得指有逻辑依据但未单列为同名定理；反驳针对原文全部或部分，详见对应行。该表不把文献归属、引言和展望当作已验证的数学环境。

|文件|行|环境|原标签|判定|证据与限定|
|---|---:|---|---|---|---|
|Chapter_Preliminary|7|definition||定义|非空与结合律；GreenBase.assoc 使用结合律；非空在需要时单列。|
|Chapter_Preliminary|13|definition||勘误|子半群应显式非空；空集对乘法也封闭。|
|Chapter_Preliminary|18|definition||定义|幺元：BasicAudit.UnitOf。|
|Chapter_Preliminary|22|lemma||已证|BasicAudit.unique_unit。|
|Chapter_Preliminary|26|definition||定义|有幺元的半群；与 UnitOf 合读。|
|Chapter_Preliminary|30|definition||定义|S¹：TraceGreen.act 中 none 表示幺元；已有幺元时测试重复而不改变等式。|
|Chapter_Preliminary|46|definition||定义|BasicAudit.Hom；幺半群同态还需保持单位元。|
|Chapter_Preliminary|54|definition||已证|单侧与双侧相容：BasicAudit.split_compat。|
|Chapter_Preliminary|65|definition||定义|KernelMeet.Cg 含等价性与相容性；不要求乘法交换。|
|Chapter_Preliminary|75|lemma||已证|BasicAudit.quotient_semigroup，含非空及自然映射。|
|Chapter_Preliminary|84|lemma||已证|BasicAudit.homKernel、factor：唯一性、同像与分解。|
|Chapter_Preliminary|103|definition||定义|幂等写为 m a a = a。|
|Chapter_Preliminary|110|definition||定义|带与半格；GreenFoundation.meetId 验证交换幂等元的积仍幂等。|
|Chapter_Preliminary|114|definition||定义|与所有元素交换，区别于 E 的中心化子。|
|Chapter_Preliminary|119|definition||勘误|应称幂等元集 E 的中心化子；CentralPowers.Cent。|
|Chapter_Preliminary|127|definition||勘误|KernelMeet.Kernel：存在幂等见证且与之同余，不是存在蕴含。|
|Chapter_Preliminary|132|definition||定义|TrEq 对两个幂等元逐点比较关系。|
|Chapter_Preliminary|137|definition||定义|PullbackR.Sep。|
|Chapter_Preliminary|147|definition|Green_Relation|勘误|GreenRelations.L、R、missing_one：乘子取自 S¹。|
|Chapter_Preliminary|168|definition||已证|GreenRelations.regL、regR；任一侧已足以刻画正则性。|
|Chapter_Preliminary|175|definition||定义|正则且幂等元交换。|
|Chapter_Preliminary|181|definition|star_Green_Relation|定义|TraceGreen.Lstar，反乘法给 R*。|
|Chapter_Preliminary|197|definition||定义|两侧星类各有幂等元；不替代混合类条件。|
|Chapter_Preliminary|204|definition||定义|富足且幂等元交换。|
|Chapter_Preliminary|210|definition|sim_Green_Relation|定义|TraceGreen.Rtilde 与反乘法；GreenRelations.star_tilde。|
|Chapter_Preliminary|229|definition|sim_weakly|定义|两侧波浪类各有幂等元。|
|Chapter_Preliminary|236|definition||定义|半富足且幂等元交换。|
|Chapter_Preliminary|243|definition||定义|混合关系为 L* 与 R~；MuOrder.MixedH。|
|Chapter_Preliminary|260|definition|ast_sim_weakly|定义|GreenBase.left、right；cc 单列，不属于 r-宽大本身。|
|Chapter_Preliminary|266|definition||定义|幂等元集乘法封闭；与交换性不同。|
|Chapter_Preliminary|271|definition||定义|Connection.Base 中的支撑及幂等元交换。|
|Chapter_Preliminary|285|definition||定义|KernelMeet.Good、tests_iff，商的全体幂等元。|
|Chapter_Preliminary|297|lemma|rho_good_IFF|反驳|NewIdempotent.criterion_false；限主线可用 GoodCriterion.printed_iff。|
|Chapter_Preliminary|307|lemma|E_commute_imple_unique|已证|Separation.unique_idempotents；存在性来自 r-宽大。|
|Chapter_Preliminary|315|definition||定义|IdempotentConnection.TypeA 是裸条件；GreenFoundation.TypeA 另有 cc。|
|Chapter_Preliminary|323|axiom||已证|NineAxioms.equivalent、omitted：重复 (i) 不改变类。|
|Chapter_Preliminary|350|corollary||反驳|WeakFour.bad_restriction 否定裸条件下 (ea)⁺；有 cc 时成立；其余支撑等式见 GreenFoundation。|
|Chapter_WealyTypeA|10|lemma|a_rho_b_imple_a+_rho_b+|已证|Separation.supports。|
|Chapter_WealyTypeA|26|theorem|x2_rho_x_imple_x_rho_e|已证|KernelPower.idempotent_lift、Separation.supports；幂等元的两种支撑均为自身。|
|Chapter_WealyTypeA|50|lemma|S_rho_is_weakly_type_A|已证|ChapterThreeAudit.quotient_closed：从原始结构构造商及两种支撑。|
|Chapter_WealyTypeA|71|lemma|Ras_E=R_E|已证|GreenRelations.R_idem。|
|Chapter_WealyTypeA|75|lemma|Ras_keep_to_div|已证|ChapterThreeAudit.quotient_cc：商上波浪 R 左相容。|
|Chapter_WealyTypeA|102|corollary|a_in_Ezeta_imple_a_in_Has|已证|CentralPowers.supports。|
|Chapter_WealyTypeA|114|lemma|Ezeta_a_ast=a_n_est|勘误|CentralPowers.all_powers，n≥1，末行改加支撑。|
|Chapter_WealyTypeA|133|definition|def:IC|已证|Connection.Connects、unique_map、multiplicative。|
|Chapter_WealyTypeA|150|definition|def:alpha_beta|勘误|alpha、beta 的定义域依赖 a；应作部分映射或先作全变换扩张。|
|Chapter_WealyTypeA|161|lemma||已证|PartialAction.restriction：两侧都等于对角线。|
|Chapter_WealyTypeA|181|lemma||已证|ChapterThreeAudit.round_trip：主理想上往返为恒等，第二复合次序为 βα。|
|Chapter_WealyTypeA|192|lemma|lem:prop_of_alpha|修订|both_hom 推出保序；rho_mul、lam_mul 与 PartialAction.domains 证明实际复合定义域及乘法律。|
|Chapter_WealyTypeA|226|corollary|prop_of_alpha_three_equal|反驳|裸条件有 WeakFour.collision；加 cc 并量化所有 a 后见 A_iff_injective、A_to_inverse。|
|Chapter_WealyTypeA|283|corollary||已证|ChapterThreeAudit.alpha_connects：指定的 α 是连接双射，乘法保持由 multiplicative 给出。|
|Chapter_WealyTypeA|287|corollary||反驳|WeakFour.not_connected；修订版 ic_iff_cc。|
|Chapter_WealyTypeA|308|definition||反驳|printed_fails；λ 应使用 (ax)⁺，不是 (xa)*。|
|Chapter_WealyTypeA|326|definition|def:rhoa_lambdaa|勘误|只能对 α 的实际定义域使用 xα；注意逆映射的定义域为原像集。|
|Chapter_WealyTypeA|360|lemma||修订|PartialAction.project、inverse_tests 验证两坐标分解，λ 取 (ax)⁺。|
|Chapter_WealyTypeA|377|definition||勘误|第二坐标反向乘法；需与修订的 λ 一并使用。|
|Chapter_WealyTypeA|382|lemma||修订|RepresentationAudit.rho_mul、lam_mul；原版被 printed_fails 否定。|
|Chapter_WealyTypeA|397|proposition|ker_xi=mu|修订|corrected_kernel 验证修订表示的核；不增加 S 有单位元的假设。|
|Chapter_WealyTypeA|427|lemma|xi_is_good|修订|no_inner_inverse 否定像内正则性；核好性改用 MuGood.mu_good。|
|Chapter_WealyTypeA|477|corollary|mu_is_good|已证|MuCongruence.mu_greatest、MuGood.mu_good。|
|Chapter_WealyTypeA|481|proposition|ide_sep_iff_contained_in_Has|勘误|Separation.iff_mixed；每个 H 类至多一个幂等元，非必有。|
|Chapter_WealyTypeA|492|corollary||已证|Separation.mu_separates。|
|Chapter_01|13|lemma|tr_good_C_is_normal_C_on_E|已证|GreenFoundation.baseData 中 normalL、normalR 和 baseLaws.meet。|
|Chapter_01|23|lemma||已证|TraceFormula.witnesses，两个方向。|
|Chapter_01|41|theorem|s_p is minimum ker = p|已证|TraceCongruence、TraceGreen、TraceFormula.lower_bound；正规同余按幂等元对表示。|
|Chapter_01|126|corollary|rho t|已证|GreenFoundation.traceStep_spec。|
|Chapter_01|150|theorem|ker rho t|勘误|TraceKernelAudit.chapter4_three：γ 统一改成 ρ。|
|Chapter_01|197|theorem|ker_rho_is_normal_ssg|已证|NormalKernel.kernel_normal，勿假设 1∈S。|
|Chapter_01|221|theorem|Def tau_N|勘误|TauClosure：按存在表示读；覆盖含幺元的四种上下文。|
|Chapter_01|269|theorem|Def lambda_N|勘误|generated_min、chainKernel、below_same_kernel；最小性指包含 τ 的同余。|
|Chapter_01|290|corollary|hat lambda = rho_k|已证|KernelClosure.closure_is_k；候选非空不足以保证最小性。|
|Chapter_02|13|lemma|Has_left_cancellative|已证|HClassAudit.class_monoid，不假设右消去。|
|Chapter_02|18|proposition|def:P-congruence|反驳|逐元素存在版本有 n=1 问题；PEquivalence.four_repaired 用统一 n≥2。|
|Chapter_02|82|corollary|gk_is_P|已证|KernelPower.k_preserves、GreenFoundation.kernelStep_P；采用修订 P。|
|Chapter_02|106|theorem|gt_is_P|已证|TraceWitness、QIntegrated、MinNetwork.nt；采用修订 P。|
|Chapter_02|151|definition|Def Condition Q|定义|QCondition.Qn，Lean j 对应 n=j+1。|
|Chapter_02|163|lemma|g_Q|已证|PEquivalence.self_Qn。|
|Chapter_02|178|theorem|rho_sse_g1_y_in_ker_g1|已证|ChapterFiveAudit.kernel_trigger：未要求较小同余好。|
|Chapter_02|205|proposition|rho_sse_g1_and_ker_rho=ker_g1_r_Q|已证|ChapterFiveAudit.same_kernel_Q：可去掉中间同余好性。|
|Chapter_02|222|corollary|g2_g1_is_Q_n|已证|QIntervals.lower_Q 取两个端点。|
|Chapter_02|229|theorem|g2_min_Qn|已证|QIntegrated.integrated_Qn，交构造替代最小元跳步。|
|Chapter_02|256|proposition|g2 to g1 is Q|已证|QIntervals.lower_Q_iff。|
|Chapter_02|282|corollary|g2_min_Q|已证|ChapterFiveAudit.least_all_Q：全称最小性。|
|Chapter_02|299|proposition|g1 to g is Q|已证|QIntervals.upper_Q。|
|Chapter_02|321|corollary||反驳|FullIntervalExample.counterexample；修订用 comparable_Q。|
|Chapter_02|328|corollary|Q_is_P|勘误|PEquivalence.Qn_implies_P，指数应为 n+2,n+1。|
|Chapter_02|340|corollary|g1_g2_P|已证|MinNetwork.nt、nk。|
|Chapter_02|369|lemma|N=ker_d1|修订|KFamily.family_iff、family_central：K 改全称，ea=e。|
|Chapter_02|392|proposition|N_is_normal|修订|KFamily.family_normal。|
|Chapter_02|407|corollary|xny_in_N_imple_xmy_in_N|修订|KFamily.replace_same。|
|Chapter_02|423|corollary|xay_Has_xey|修订|KFamily.context_H。|
|Chapter_02|450|lemma|tau_three_prop|修订|KClosure.special_eq、TauClosure；证明中传递应改相容。|
|Chapter_02|493|corollary|tau_sse_Has_or_d2|已证|ChapterFiveAudit.special_below（全称 K）。|
|Chapter_02|505|proposition|lambda_three_prop|修订|special_eq 改写后用 TauClosure 的链归纳。|
|Chapter_02|541|corollary|lambda_sse_delta_2_or_Has|已证|ChapterFiveAudit.chain_below（全称 K）。|
|Chapter_02|555|corollary|ker_hat_lambda_props|修订|KClosure.hat_properties、hat_eq。|
|Chapter_02|574|theorem|delta_is_Q|修订|KClosure.hat_Q。|
|Chapter_02|621|corollary|hat_lambda_eqs_delta_2|修订|KClosure.hat_eq。|
|Chapter_02|634|definition||定义|QuotientK.Rn，量化所有幂等元。|
|Chapter_02|646|proposition|Q_sse_R|已证|PEquivalence.arbitrary_Qn_implies_Rn，无好性前提。|
|Chapter_02|657|proposition||勘误|Rn_implies_P；指数应为 n+2,n+1。|
|Chapter_02|668|lemma||勘误|self_Rn；结论中的 ρ 应为 γ。|
|Chapter_02|678|lemma|g3 to g2 are R|已证|GammaThree.R_of_trace_below。|
|Chapter_02|702|corollary|g_g1_g2_g3_are_R|已证|ChapterFiveAudit.four_R：四个节点的 R 条件，好性由节点构造和 rMeet_spec 保证。|
|Chapter_02|708|lemma|tr_theta=tr_beta_imple_tr_theta=tr_g3|已证|PullbackR.close_R 内部的迹包含链。|
|Chapter_02|725|lemma|t/g is KP|修订|DownGood.quotient_KP，采用全称 K。|
|Chapter_02|794|lemma|rho_Q_and_tr_rho_eq_tr_theta|修订|FinalR.quotient_comparison、PullbackR.pull_witness。|
|Chapter_02|840|theorem|g3_min_R|修订|GreenFoundation.original_min_R；比较同余为拉回的 ρ 而非 γ₃。|
|Chapter_02|863|proposition|Rn_eq_R|已证|RInterval.R_interval_iff；非从最小性倒推。|
|Chapter_02|896|remark|characteration_is_not_good|反驳|七元反例否定全区间。上、下区间分列；最小普通 R 同余可能非好，见 OrdinaryMin.strict_gap（独立例证，并非由原引理推出）。|
|Chapter_02|912|definition|Def min-network|勘误|MinNetwork.levels、edges。迹为 tr βᵢ=tr αᵢ₊₁；并集指标统一。|
|Chapter_02|935|proposition|min_network_is_P|已证|MinNetwork.Node 带好性及 P；universal 给出起点。|
|Chapter_02|948|theorem|min_network|已证|MinNetwork.network_Q、network_R；不含严格下降的断言。|



