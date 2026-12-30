# Eff 论文投稿前的 Lean 待办清单

按[论文稿](papers/eff/main.tex)核对以下各项。投稿前优先核对正文与 Lean 的对应关系，说明外部假设，并确保审稿人可以独立复现。若只补一项 Lean 证明，优先做命题 3.8(2) 的特征 2 曲面情形。

## P0 · 投稿前完成

- [ ] **1. 保存审稿包草稿。** 将 `/tmp/eff-referee.3FKiHEbM/` 下的 `eff-lean-review.zip` 和 `submission-notes.md` 转存到长期保存的位置。核对压缩包中相对 `cfb3c26` 有改动的 [ProjectionNormal.lean](lean/Surfaces/Surfaces/Eff/ProjectionNormal.lean) 和 [Cover.lean](lean/Surfaces/Surfaces/Red/Duality/Cover.lean)，确保最终版本包含所需改动。
- [ ] **2. 核对命题 3.8(2) 在特征 2 下的应用。** 在正文中逐步核查 $K(T)^2\subseteq K(X)$ 及由此得到 $2L\sim0$ 的下降论证。说明审稿包的 `nefTwo` 通过[另一条曲面证明](lean/Surfaces/Surfaces/Eff/Power.lean)得到结论。一般维数的命题、多重亏格判据及其部分逆命题仍须单独核查。
- [ ] **3. 对齐定理 1.7 和命题 7.1 的覆盖构造。** 从 $L^{\otimes p}\simeq\mathcal O_X$ 的平凡化出发，写清分次代数与 [Lean 局部方程](lean/Surfaces/Surfaces/Eff/TwistScheme.lean) $z^p=ta$ 的对应，核对换标架、粘合及典范线丛的拉回。说明 [Twist.twisted_cover](lean/Surfaces/Surfaces/Eff/TwistedCover.lean) 如何使用给定的对偶化线丛。
- [ ] **4. 核对引理 5.3 与特征 3 的指数 6。** 将截面、光滑性、次数和行列式条件逐项对应到 [symbol_normal_power](lean/Surfaces/Surfaces/Eff/SymbolNormal.lean) 与 [NegativeRuling.jacobian_powers](lean/Surfaces/Surfaces/Eff/CaseB.lean)，标明法丛的两个可能指数怎样用于定理 1.1(B)。
- [ ] **5. 逐项核准外部假设及出处。** 对照[假设清单](lean/Surfaces/EFF_ASSUMPTIONS.md)与 [StrictInputs.lean](lean/Surfaces/Surfaces/Eff/StrictInputs.lean)，核对定理 1.1(A) 使用的光滑曲面指数 12、定理 1.4 给定的 Albanese 映射和推论 1.6 的额外输入。定理 1.5 分开列明充分条件，$p\ge5$ 用曲面解消，$p=3$ 再加点爆破消去不定点，$p=2$ 还需高亏格曲线的 Abel 映射。
- [ ] **6. 更新[仓库首页](README.md)和论文的 Formalization 段。** 将定理 1.3 的链接指向 [order_five_unconditional](lean/Surfaces/OrderFive.lean)。分别说明[例子已证明的整除性](lean/Surfaces/OrderFive/Optimal.lean)与仍需几何输入的一般上界。前者给出 $60\mid n_{\mathrm{can}}$ 和 $30\mid n_{\mathrm{Pic}}$。
- [ ] **7. 完善 AI Statement。** 逐项注明正文的数学构造与证明、原有 Lean 开发、审稿检查文件和脚本中 AI 的实际贡献，以及作者完成的核查。按最终目标期刊的指南复核。
- [ ] **8. 冻结投稿版本并独立复现。** 核对论文、审稿指南和 Lean 声明的编号与版本。保留两个 Lake 项目的工具链、依赖清单与所有必需源码。在未复用本机编译缓存的干净环境中解压最终审稿包，运行 `bash verify.sh`，确认三项检查全部通过。保存日志和 SHA-256，随稿附包或提供固定版本链接。

## P1 · 优先补强的 Lean 证明

- [ ] **9. 直接形式化命题 3.8(2) 的曲面应用。** 在 $p=2$ 时从正文的扭子假设推出函数域包含关系，接上 [height_descent](lean/Surfaces/Surfaces/Eff/Descent.lean)，为 $L^2=1$ 添加独立检查。
- [ ] **10. 消去 PointElimination 假设。** 从[正则曲面理想主化](lean/Surfaces/Surfaces/Eff/RegularPrincipalization.lean)和[局部延拓](lean/Surfaces/Surfaces/Eff/ProjectiveExtension.lean)出发，构造 [BlowupTower.lean](lean/Surfaces/Surfaces/Eff/BlowupTower.lean) 所需的全局交换图，再更新定理 1.1 和 1.5 的假设清单。

## 后续研究 · 可在投稿后继续

- [ ] **11.** 形式化任意底域上所需的曲面解消定理，消去 `SurfaceResolution`。
- [ ] **12.** 形式化光滑曲面分类中用到的结论，优先处理代数闭域上 $K\equiv0$ 推出 $12K\sim0$ 的情形。

## 已完成的核查

2026 年 12 月 28 日，本机通过了 [EffAudit.lean](lean/Surfaces/EffAudit.lean) 和 [OrderFiveAudit.lean](lean/Surfaces/OrderFiveAudit.lean)。独立审稿包也已在复用本机缓存的解压副本上通过 `bash verify.sh`，覆盖 16 个重点声明和 907 个项目模块。第 8 项仍需在干净环境中复现。
