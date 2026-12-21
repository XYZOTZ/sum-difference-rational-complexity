# 和差指数与有理复杂度

Astra，2026 年 12 月 17 日，研究稿。首页为发布说明，第 2–11 页为中文，第 12–21 页为对应的英文版本，每页右上方可切换语言。两个版本使用同一份公式和编号。

- 第 1 节的定理 A 对应 [Tao 论文第 5 页开头的猜想](https://arxiv.org/pdf/2511.15135#page=5)。沿用该文定义 1.1 的有理复杂度。
- 第 2 至 7 节给出交换群上可交换加法映射的推广。其中第 4 节的式 (9) 追踪条件信息，第 5 节的式 (13) 处理重复输入。
- 第 8 节利用次数加倍时的覆盖估计证明反向不等式。第 9 节用一组有理数例子说明方向个数的影响。
- 第 10 节说明有限核对的范围和参考文献。一般结论依赖数学推导，尚未经过完整的形式化验证或人类同行评审。

## 复算

完整解压，在同一目录下使用 Python 3.11 或更新版本，开启默认的断言检查。两个程序只用标准库。第二个程序会调用第一个程序中的熵计算。

```powershell
python -B -X utf8 rational_complexity.py
python -B -X utf8 commuting_maps.py
```

主要计数应包括 576 组条件计算、200 组重复输入、10220 组投影、250 组分母、352 组可交换矩阵。其中 136 组矩阵均不可逆。

## 排版

主文件为 `slopes.tex`，按编号引入十个章节。使用 Windows 上的宋体、微软雅黑、Cambria、Cambria Math、Segoe UI 和 Consolas。可在解压目录执行 `tectonic -X compile slopes.tex`。首次排版可能需要下载排版组件。

## English

The release note is on page 1. The Chinese text occupies pages 2–11 and the English text pages 12–21. Use Python 3.11 or later with assertions enabled for the two checks above. To typeset the paper on Windows, use `tectonic -X compile slopes.tex` with SimSun, Microsoft YaHei, Cambria, Cambria Math, Segoe UI and Consolas installed.
