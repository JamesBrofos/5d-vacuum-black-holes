# References

The study works from two papers by James Lucietti and Fred Tomlinson. Their files are not committed to this repository, because their redistribution licenses are unclear. Download them with the commands below; the notes and scripts expect these paths.

| Folder | Paper |
| --- | --- |
| `lucietti-tomlinson-2021/` | *On the nonexistence of a vacuum black lens*, arXiv:2012.00381v2, JHEP 02 (2021) 005. Defines the problem; equation numbers in the notes refer to its PDF. |
| `lucietti-tomlinson-2020/` | *Moduli space of stationary vacuum black holes from integrability*, arXiv:2008.12761v2. Gives the general solution on the axes and horizon used to derive the residues. |

```sh
cd references

mkdir -p lucietti-tomlinson-2021/source && cd lucietti-tomlinson-2021
curl -L -o paper.pdf https://arxiv.org/pdf/2012.00381v2
curl -L -o source.tar.gz https://arxiv.org/e-print/2012.00381v2
tar -xzf source.tar.gz -C source
pdftotext -layout paper.pdf paper.txt
cd ..

mkdir -p lucietti-tomlinson-2020/source && cd lucietti-tomlinson-2020
curl -L -o paper.pdf https://arxiv.org/pdf/2008.12761v2
curl -L -o source.tex.gz https://arxiv.org/e-print/2008.12761v2
gunzip -c source.tex.gz > source/paper_v2.tex
pdftotext -layout paper.pdf paper.txt
```
