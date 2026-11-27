# 第八轮 CAS 精确复算

本目录对应 `manuscript_section_revised.tex` 的 SHA-256 `3fb28e722b585e4efca6004e13536caa432a42f419f922cf2e526c1e125e05cc`。核验按同一输入比较有理数、Laurent 系数或规范多项式系数。行号、归一化和适用域见[计算覆盖表](round8-coverage.md)。

准备 Python 3.11 或以上版本、SymPy 和有权限运行的 Wolfram Engine，并将 `wolframscript` 加入 PATH。记录使用 Python 3.13.5、SymPy 1.14.0 和 Wolfram Engine 15.0.1。下列命令从仓库根运行。输出目录须是新目录。

```text
python -B -X utf8 cas/replay.py all --output ./round8-cas-run
```

也可将 `all` 换成 `appendix-a`、`pfaffian`、`residues`、`conversion`、`soft-shift`、`assembly`、`check22-domains` 或 `elementary`。入口校验执行文件和数值证据的 SHA-256，在所选输出目录写入两端结果、标准输出、退出状态和简明收据。冻结 Python 脚本的一切生成文件都写入该目录。精确值用有理数字符串表示，除另行说明的历史 Wolfram 记法外，多项式系数均由常数项开始排列。

| 入口 | 复算内容与结果 |
|---|---|
| `appendix-a` | 冻结原样重跑和 Wolfram 密矩阵递推，逐项比较 447 个记录，包括奇数振幅、Cayley 加权展开、四点、缩放、66 条复本软路径、分母与极点以及 W1/W3/W4。[精确结果](round8-appendix-a.json) |
| `pfaffian` | 首行展开与反对称消元。保留核向量、删法、矩阵、子式和各类样本的审读记录。[审读](check23-reviewed.md) · [精确结果](check23-reviewed.json) |
| `residues` | 式 (A.7) 中 67 个留数和两棵低点树的乘积，28 个非零。[精确结果](round8-residues.json) |
| `conversion` | 式 (3.52) 的符号分子、分母和交叉相乘残差，以及 12 个嵌入点。分子的系数为 −1，分母系数为 2，残差为 0。[精确结果](round8-conversion.json) |
| `soft-shift` | 四维曲线构型、Gram 子式、平移后多项式、软点余式和 W2 的 530 个道值。[精确结果](round8-soft-shift.json) |
| `assembly` | 243 个投影树和 14 个 Cayley 树的值，外加软路径与软面上线性限制的秩。[精确结果](round8-assembly.json) |
| `check22-domains` | 原 11 条轨迹及新增四点单道轨迹。比较两棵树和带相位差的全有理式，回读冻结 Laurent 系数并检查端点域。[精确结果](round8-check22-domains.json) |
| `elementary` | 第三批历史 I1–I7 的精确 Wolfram 记录，核验同一驱动的输出。[历史结果](batch3-elementary.json) |

`frozen/` 中的脚本和 JSON 来自冻结包。`inputs/` 保存复算采用的矩阵、数表和部分原始输出。`wolfram/` 保存已运行的原生驱动。Python 入口中的路径调整让同一计算可在独立目录运行。核验结论限于所列数值、轨迹和显式代数式。任意点数的证明见论文及其 Lean 对照表。

