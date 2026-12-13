# 有序图中非嵌套三匹配的极值

[阅读中文 PDF](main.pdf) · [英文原稿](../main.pdf) · [中文 LaTeX 源码](main.tex)

本阅读版根据 Qingkang Geng 的英文论文改写，增加五种匹配的图示和分步解释。先读第 2 页的模式表，再看第 4 页的顶点合并和第 8 页的主定理证明。长边上界的推导见第 5–7 页。

[Zenodo 初版](https://doi.org/10.5281/zenodo.25146202)收录了英文论文和形式化工程。中文阅读版在归档后加入 GitHub，采用 [CC BY 4.0](../../LICENSES/CC-BY-4.0.txt) 许可。

## 本地编译

在本目录用安装了 xeCJK 的 TeX Live 运行以下命令。原稿使用 Windows 字体 SimSun、SimHei 和 Times New Roman。[参考文献](references.tex)随源码提供，无需运行 BibTeX。

```sh
xelatex -no-shell-escape -halt-on-error main.tex
xelatex -no-shell-escape -halt-on-error main.tex
```
