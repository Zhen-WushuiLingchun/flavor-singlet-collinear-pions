# 论文、Lean 证明与 CAS 证据

[对照表](paper-lean-cas.csv)用稳定行号定位论文中的命题、等式和约定。行号对应 SHA-256 为 `3fb28e722b585e4efca6004e13536caa432a42f419f922cf2e526c1e125e05cc` 的冻结论文。Lean 用数学定义和定理陈述记录证明，CAS 是用于核验系数与数值的计算机代数系统。表中的「核对分类」说明该行有什么证据，「作用」说明论文怎样使用相应输入。一个条目可以同时有数学证明和对象识别说明。阅读有假设的命题时，要连同「适用范围」和所链接的 Lean 陈述一起看。

## Lean 证明与发布核查

Lean 证明的是用库中的定义和明确的数学前提写出的命题。「冻结陈述」是事先确定的定理类型，包含对象、量化范围和全部假设。第八轮新增的 38 条命题包括有序树的留数、使外腿逐一变软的守恒平移、约化 Pfaffian、消去极点后的接触多项式，以及式 (3.52) 的双线性收缩恒等式。有序树按给定的外腿次序组装顶点。一个通道用一组连续外腿的总动量平方表示，留数是相应简单极点的系数。Pfaffian 是反对称矩阵的带符号配对和，约化 Pfaffian 用删去两行两列后的子矩阵和规定的归一化计算。[冻结接口清单](../verification/frozen-targets-93.json) · [第八轮命题及源文件](../lean/round8-manifest.json)

| 核查 | 确立了什么 |
|---|---|
| 冷构建 | 从固定版本的源文件和依赖重新构建，1134 个库模块全部通过。 |
| 官方 Comparator | 从独立冻结的陈述出发，逐项比较定理类型和所依赖的定义，93 项全部通过。 |
| 内核重放 | 各检查器读取同一份完整导出 `423e75b386437b292b4f518363c0918d02091500245825f532e013cda65157d2`，重新核验其中的证明项。 |

核查采用固定公理清单 `propext`、`Classical.choice` 与 `Quot.sound`。

首次官方运行中，Lean 默认内核、Lean paranoid、Lean4Lean、con-leche 和 con-ron 接受了同一份完整导出。Nanoda 在两次四线程官方运行中均因内存不足退出。最后一次补充检查使用相同二进制和导出，改为单线程，23 分 25 秒后以 137 退出。自动收据保留「待判」原值，因为 Windows 转储目录中同期出现了 `snapd` 的转储。Linux 内核日志确认本次 Nanoda 进程（PID 7308）因内存不足被终止，因此最终计入前述五份接受结果。[验收收据及内核日志摘录](../verification/final-93.json)

这三项核查建立了库中形式命题及其证明的可信度。把这些形式对象解释为论文的物理振幅，要使用下面列出的识别关系。[导出与重放说明](../verification/README.md)

## 输入在证明中的三种作用

统计范围为「文献输入」「物理输入」「约定或定义」及「约定」四个核对分类，共 189 行。两类约定合计 87 行，保留对照表中的原分类。包含对象识别说明、同时已获 Lean 证明的条目按「Lean 已证」分类，单独登记。

| 作用 | 行数 | 为什么需要，以及对证明的影响 |
|---|---:|---|
| 对象识别 | 111 | 用文献公式、偏振选择或归一化约定，把一个 Lean 定义和论文中的物理或文献对象对应起来。定理直接使用这些定义，识别所用的外部结果不列作定理前提。若需要修订识别关系，应重审相应的物理解读。定理在其原有定义及假设下仍然成立。 |
| 另一证明路线 | 76 | 给出论文中的独立推导或物理解释，例如未投影张量振幅如何按物理态缝合。对应的 Lean 结论从另一组明确的数学定义和假设推得。表中逐行指出承担相应结论的定理。 |
| 数学步骤内 | 2 | 数学条件实际进入所述等式。相应定理把条件显式写成假设或编码在其对象的定义中，因此结论适用于这些条件给定的范围。 |

### 数学推导实际使用的前提

在 P055 和 D033，动量守恒和母动量的零质量条件 $P^2=0$ 给出 $t_j+t_k=s_{1i}-s_{jk}$，其中源荷 $t_i=2P\cdot k_i$，Mandelstam 不变量 $s_{ij}=2k_i\cdot k_j$。论文用这个关系化简两列的共同分母与荷。Lean 的 `YMEYM.DiskKernelRows.source_five_core` 用五个独立不变量 $(a,b,c,d,e)=(s_{12},s_{13},s_{14},s_{23},s_{24})$ 写出这些运动学条件对应的表项等式，并要求 $b+c+d+e$、$b+e$ 和 $c+d$ 均非零。证明在该端点表上计算六点排序的立方源系数，用于论文的五点种子。这里的分母条件和表项等式决定定理的适用范围。[定理及坐标假设](../lean/YMEYM/DiskKernelRows.lean)

### 物理输入怎样进入论文

26 个「物理输入」行的作用全部是「另一证明路线」。这里的张量路线直接处理有偏振指标的盘振幅。切口缝合是把一个留数写成两侧的低点振幅，再对传播的内部态求和。对应的 Lean 路线处理代数盘源、周期系数和有序手征树，并在各定理自己的正则性和运动学条件下得出结论。

| 稳定行号 | 论文使用的物理输入与相关 Lean 结论 |
|---|---|
| `P006.2`、`P033.2`、`P073.1`、`P073.2`、`P073.3`、`P074`、`D045`、`P075`、`D046`、`P076.1`、`P076.2`、`P078`、`D048`、`P080`、`P097`、`D062`、`P098` | 论文缝合未投影盘振幅，并用迹方向的反射和物理态求和解释中间的 π 介子（pion）因子。`YMEYM.LowerCyclicIH265.cyclicCutResidueIdentity_of_IH` 从标量切面数据、守恒及无质量条件、相关道的正则性和严格低点归纳得到留数等式。 |
| `P081.1`、`P081.2`、`P092.2`、`P093`、`D059`、`P095`、`D061`、`P096.1` | 论文在半母动量道上对低点张量做因子化，再用相反相位消去留数。`YMEYM.PositionalDenominatorDictionary220.actual_source_half_parent_regular_of_generic` 从代数盘源、满足规定简单零的半母道及其余道的正则性得到幂级数代表。 |
| `P099.3` | 论文用四点张量振幅识别单个硬腿一侧的例外切口。`YMEYM.LowerCyclicIH265.source_sub_tree_regular_soft_boundary` 在指定的守恒、无质量和正则软路径上证明标量源与局域树之差有幂级数代表。 |

## 对象识别索引

以下列出输入分类中全部 111 条对象识别行。每组把识别的库定义、稳定行号和该输入服务的论文步骤放在一起。若一项物理公式同时确定了几个定义，这些定义列在同一格。这里的「盘周期」是开弦有序盘积分低能展开中与树振幅列相乘的系数矩阵，BG 指通过较短有序字的电流生成较长电流的 Berends–Giele 递推。Kawai–Lewellen–Tye（KLT）关系组织弦振幅中的周期和运动学核。

### 盘振幅、周期和排序权

| Lean 对象 | 稳定行号 | 论文怎样使用这个识别 |
|---|---|---|
| `YMEYM.DiskSource.diskSource` | `P001.1`、`P002.1`、`P009.1`、`P010.1`、`P011`、`D003`、`P013`、`P014` | 用盘关系把一个盘内引力子写成两个各携带半动量的边界插入，指定标量源所对应的投影振幅。 |
| `YMEYM.DiskSource.diskSource` | `P021`、`P031.2`、`D017`、`P043.2`、`D024.2`、`P189`、`P190.2`、`D111`、`P191.2` | 固定两条围道的相对贡献、外波单位与整体归一化，把物理混合盘的系数对应到标量源。 |
| `YMEYM.DiskKernelRows.K1row` | `P002.2`、`P018`、`D007` | 用场论极限把领头的排序权重对应到线性核行。 |
| `YMEYM.DiskKernelRows.K1row`、`YMEYM.DiskKernelRows.K3row` | `P003.5`、`P019.2`、`P039.2`、`D021.3` | 盘权由动量和排序给出，有限矩阵的线性容许把偏振投影移入每个有序振幅。 |
| `YMEYM.DiskKernelRows.K1row`、`YMEYM.DiskKernelRows.K3row` | `P009.2`、`P012`、`D004`、`P025.2` | 正弦权与相位取偶的约定确定线性核与立方核。取相位组合时固定树振幅列和偏振。 |
| `YMEYM.DiskKernelRows.diskSourceCanonical` | `P058.2` | 将文献的指定六点列和库中含周期修正的复合立方行对应，固定两者的整体倍数。逐列对应需要另行比较，`source_five_core` 给出的是核行与树列的收缩值。 |
| `YMEYM.DiskKernelRows.K1row`、`YMEYM.DiskKernelRows.K3row`、`YMEYM.DiskActualPeriodSpecialization.actualPeriod` | `P032`、`D018`、`P044`、`D025`、`P191.1` | 指定线性核乘权二周期、立方核乘领头振幅两部分怎样组成标量盘源。 |
| `YMEYM.DiskActualPeriodSpecialization.actualPeriod` | `P027`、`D014`、`P028.1`、`P029`、`P117.3`、`P192` | 从固定有序基的盘周期展开中读取所需低阶系数。权二项的多项式形式容许它在该基中取软极限。 |
| `YMEYM.KLTPolynomialContinuation20261008.continuedPolynomial`、`YMEYM.DiskActualPeriodSpecialization.actualPeriod` | `P206.1` | 说明怎样从有序积分的系数过渡到用于比较的低能多项式，并保持权二周期的取值约定。 |
| `YMEYM.DiskActualPeriodSpecialization.actualPeriod`、`PionProjection.projectedTree` | `P020.1`、`D008` | 用有序开弦树等于周期矩阵乘 Yang–Mills 树向量的关系，解释从哪两个对象提取投影后的权二项。 |
| `YMEYM.DiskKernelRows.termsOf`、`YMEYM.DiskKernelRows.E` | `P022`、`D009` | Ref08 的围道公式确定排序求和项以及应在各项保留的相位。 |
| `YMEYM.DiskKernelRows.E` | `P023`、`D010`、`P024.1` | 将文献里的围道相位识别为式 (2.8) 的逆序和。库从这个标量指数定义计算核的低阶系数。 |
| `YMEYM.DiskPeriodBG.numer`、`YMEYM.DiskActualPeriodSpecialization.actualPeriod` | `P083`、`P197`、`P200.1`、`P204`、`D116`、`P205` | 把有序盘积分的边界留数对应到 BG 递推的低点卷积。先在 BG 的原始周期系数中核对，再构造权二周期，并在施加固定维度 Gram 关系之前使用该因子化。 |
| `YMEYM.DiskActualPeriodSpecialization.actualPeriod` | `P195`、`D113`、`P196` | 固定盘周期端点的弦斜率单位及其权二系数，供两种 KLT 端点归一化换算。 |
| `YMEYM.ActualPeriodTransport20261007.actualPeriod` | `P198`、`D114`、`P199.1` | 固定实际有序积分的积分顺序与 Parke–Taylor 因子的循环代表。该因子是相邻穿孔坐标差乘积的倒数，规定了按什么次序构造有序字。 |

`YMEYM.V118TrustedContracts.t1_disk_source` 证明在守恒、无质量和共同正则的域上，定义好的标量盘源等于局域手征树。`worldsheet_BG_polynomial` 和 `worldsheet_BG_regular` 分别核对清分母后的多项式及正则点上的有理系数。`worldsheet_Peano` 另证实际有序积分在给定收敛域中的右侧二阶展开，即展开余项相对二阶参数趋于零。三个 KLT 接口核对等分端点与弦斜率的换算。围道关系说明这些量在物理混合盘振幅里如何出现。[标量、积分系数及周期接口](../lean/YMEYM/V118TrustedContracts.lean)

### 投影杨–米尔斯树与局域手征源

投影用两套正交空间表示物理动量和动量复本。「迹腿」是在共同迹方向上取同一偏振的两条外腿。其余腿采用规定的动量复本偏振。

| Lean 对象 | 稳定行号 | 论文怎样使用这个识别 |
|---|---|---|
| `YMEYM.DiskSource.Cvec` | `P004.2`、`P034.2`、`D023.1` | 指定用 Cayley 参数化表示的手征树列，以及它们在盘源列中的排序。 |
| `PionProjection.projectedTree` | `P010.2`、`P010.3`、`P019.1`、`P034.1`、`P035`、`D019`、`P036`、`P046`、`D027` | 指定两条迹腿的共同偏振、动量复本空间及等分的两条边界腿，解释哪几列有序 Yang–Mills 树进入投影。 |
| `PionProjection.projectedTree` | `P038`、`D020`、`P043.1`、`D024.1`、`P190.1` | 对应衔接 Cayley 手征树时的偶数点相位，以及两条外波各从半量归一恢复时的整体四倍。 |
| `PionProjection.projectedTree` | `D104.3`、`P181`、`D105`、`P183`、`D107`、`P184`、`D108` | Cachazo–He–Yuan（CHY）公式把树振幅写成由散射方程约束的积分。矩阵、约化 Pfaffian 及测度单位给出该积分与有序投影树之间的对应。 |
| `YMEYM.ChiralAction.treeSum` | `P005`、`D002`、`P059.1`、`P059.2`、`D036`、`F001` | 由局域源作用量和 Cayley 参数中的外波约定确定四个定向导数、源顶点与交换图，从而指定有序树的求和。 |
| `PionProjection.HiddenZeros.F` | `P007.3` | 用换场和交替四次顶点的文献解释，将 Cayley 与有限顶点表述对应到同一个手征源。 |

`PionProjection.regularContract` 和 `PionProjection.endpointContract` 处理共同正则域与等分端点上的形式树。局域源的形式结果使用已定义的 `treeSum` 和顶点系数。相应物理对象由上表的偏振和作用量字典确定。[投影接口](../lean/YMEYM/PionProjection.lean) · [手征作用量定义](../lean/YMEYM/ChiralAction.lean)

### 接触项、软平移与隐藏零点

| Lean 对象 | 稳定行号 | 论文怎样使用这个识别 |
|---|---|---|
| `YMEYM.EndgameFrame262.ContactRep` | `P104`、`D064`、`P105.2` | 将代数盘源与局域手征树的差对应到接触余项。先核对留数抵消，再把软零点用于这一余项的多项式代表。 |
| `PionProjection.SoftShift.sh` | `P119.1`、`P119.2`、`D074`、`P120.1` | 将每条腿缩放为 $(1-a_i z)p_i$。在共同守恒的平移上，各腿的软点给出用于次数论证的零点。 |
| `PionProjection.SevenVertex.dV7` | `P121.2`、`P217`、`D122` | 指定七点的局域接触顶点，用其二阶单态软零说明唯一性证明需要区分二阶和三阶条件。 |
| `PionProjection.HiddenZeros.Skinny` | `P142.2`、`D088`、`P143` | 指定给定循环排序中的零荷与非邻接配对约束，使单条腿所对应的隐藏零点有确定的运动学意义。 |
| `PionProjection.HiddenZeros.T3` | `P147`、`D090` | 由三个奇块确定源支可置的位置，并给普通电流和带源电流指定传播子及单点值。 |
| `PionProjection.HiddenZeros.Rectangle` | `P151`、`D093`、`F004.1` | 用两个分隔腿确定开弧 $A,B$，令所有跨弧的 $s_{ab}$ 和弧 $A$ 上逐腿的源荷 $t_a$ 为零。 |
| `PionProjection.HiddenZeros.X7`、`PionProjection.HiddenZeros.Y7`、`PionProjection.HiddenZeros.f4` | `P159`、`D097` | 指定七点的四荷源分子及两条通道，确定解除一个约束时所需比较的有理式。 |

接触项的正则代表、共同软平移、七点见证与已证的隐藏零点各有自己的冻结适用范围。对照表将它们联到 `openPolynomialContact`、`commonShiftContract`、`seven_vertex`、`skinnyZero`、`rootedIdentity`、`twoPionArc` 和 `sevenCompact` 等具体结论。对这些定义的物理解释仍由上表的选择和归一化给出。[对照表](paper-lean-cas.csv)

式 (3.52) 的 P108.2、D066、P109.1 以及附录 A.1 的 P187.1 另外记有对象识别。前三行的双线性收缩恒等式和 P187.1 中的 Pfaffian 线性代数已有证明，仍按「Lean 已证」分类。附录 A.1 的组装定理显式假设裸树的迹腿独立性。`tracePairWitness` 以库里对称度规下已有的树恒等式证明这一条件。CHY 表示在论文中用于解释同一物理振幅的迹腿独立性。

## 双 CAS 核验的范围

43 个标为「双 CAS 已核」的行登记 SymPy 与 Wolfram 的精确计算，用在论文的低点展开、归一化、周期系数或其他指定的求值和比较中。核验对象可以是规范多项式系数，也可以是有明确分母条件的有限样本。对照表逐行写明它服务的论文步骤和与 Lean 证明的关系。所列 CAS 输出均未写入 Lean 定理的假设。一般点数的结论要追到相应的数学论证和 Lean 声明。[发布的精确计算](../cas/README.md) · [第八轮复算覆盖](../cas/round8-coverage.md)

查找来源时，要同时看对照表的「双CAS核验记录」与「证据位置与名称」两列。前一列主要登记本轮汇入的收据，有些条目通过后一列指向既有核验表或历史研究区。只指向历史研究区的条目保留来源索引，当前发布包可重放的计算以公开清单为准。用等式标签对应历史核验表，例如 `eq:open-four-period` 在当前对照表是 D112，在原 CAS 表仍沿用旧行号 D093。[历史等式核验表](../cas/paper-equations.tsv)

### 两项容易误读的有限证据

- **约化 Pfaffian（P187.1，`check_23`）。** 矩阵的核是被它映到零的向量空间。原六点与八点核维数 4 样本中，随机线性组合的系数按向量分量重新抽取，使 $x,y$ 未落在矩阵核里。秩为 $n-4$ 时，删两行两列的 Pfaffian 全为零，两边都会得到零，因此原两例不计作见证。用同一矩阵和真实核向量补做的双 CAS 复算是退化分支检验。非退化证据为三组核维数 2 的例、三组散射解、对投影矩阵的 261 组删法检查，另有三个负对照。Lean 的 `MinorIdentityContract` 明列核条件，`ReducedPfaffianContract` 给出散射方程情形的删法不变性。[Pfaffian 审读](../cas/check23-reviewed.md)
- **清分母差与超平面（P188.3，`check_22` 第 4 项）。** 原 11 条路径中，四点 $I=(1,2)$ 的两张抽样表成比例，端点实际是 $s_{12}=s_{23}=0$ 的零表，路径是过原点的射线。该例保留作两道交点样本。新增四点在 $s_{12}=0,s_{23}=1$ 处只碰到一道，沿 $s_{12}=t$ 的两棵树均为 $1+t$。SymPy 和 Wolfram 分别算出各条轨迹上带相位的差 $Y_n-(-1)^{n/2}A_n$，并得到同一个精确有理函数零。有限切口样本的零值佐证可除性定理的前提，单凭这些零值无法区分「在超平面上为零」与「处处为零」。一般线性可除性由 `LinearDivisorCriterion255.dvd_of_vanish_on_hyperplane` 证明。[check_22 样本域核对](../cas/round8-check22-domains.json)

## 唯一标为未形式化的命题

H18（P158.4）是更宽矩形隐藏零点的任意点数猜想。冻结研究陈述在特征零域上取偶数腿数 $r\ge 6$ 和满足 $1\le a$、$a+3\le r$ 的开弧参数。配对表须对称且对角线为零（`IsTable`），所需通道分母非零（`Regular`），并满足 `Rectangle` 的矩形零条件。猜想源函数 $F$ 在这些运动学点为零。已核验的两腿弧定理、若干宽矩形的符号计算和最多 14 个 pion 的有理样本各有其明确范围。H18 在对照表中作为待证或可证伪的研究命题，下游定理没有使用它作假设。[H18 冻结研究陈述](contracts/batch2-statements.lean.txt)
