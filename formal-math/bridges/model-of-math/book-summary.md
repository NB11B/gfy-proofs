# Gershenfeld, "The Nature of Mathematical Modeling": OCR and the inference chapters

## OCR status

- Source: `/workspace/research/model.pdf`, 346 pages, scanned images (mostly 1-bit CCITT at 300 ppi), no text layer.
- Method: `pdftoppm -r 300 -gray -png`, then tesseract 5.5.0, English, page segmentation 3.
- Output: `/workspace/research/model-ocr/pages/p-001.txt` … `p-346.txt`, combined `/workspace/research/model-ocr/model.txt` (about 107,000 words), page images in `model-ocr/img/` (about 173 MB). Script: `model-ocr/ocr.sh`.
- All 346 pages produced text. Body text is readable. Mathematics, subscripts and figures are garbled, as expected from OCR of formulas. Contents pages have noisy dot leaders, but the headings and page numbers are legible. Pages with very little text are covers, part dividers and figure pages.

## Table of contents (book pages)

- Preface xi; 1 Introduction 1
- Part One: Analytical Models 5 — 2 Ordinary Differential and Difference Equations 9; 3 Partial Differential Equations 24; 4 Variational Principles 34; 5 Random Systems 44
- Part Two: Numerical Models 63 — 6 Finite Differences: ODEs 67; 7 Finite Differences: PDEs 78; 8 Finite Elements 93; 9 Cellular Automata and Lattice Gases 102
- Part Three: Observational Models 111 — 10 Function Fitting 115; 11 Transforms 128; 12 Architectures 139; 13 Optimization and Search 156; 14 Clustering and Density Estimation 169; 15 Filtering and State Estimation 186; 16 Linear and Nonlinear Time Series 204
- Appendices 225–329; Bibliography 330; Index 340

PDF page = book page + 2 in the main text.

## Summary of the inference and model-fitting chapters (paraphrase)

Part Three opens on book p. 113 by turning from exploring a known model to inferring a model from data. It names two tasks, choosing the model's form and fixing its parameters, and two error types: model mismatch, when the model cannot represent the data, and model estimation error, when the parameters are wrong. Reducing one tends to raise the other, the bias/variance tradeoff. It warns that every "best" fit is best relative to some chosen error measure.

Chapter 10, Function Fitting (pp. 115–127), frames fitting through description length: a useful model sits between listing the data and giving a minimal description that needs a huge interpreter. It derives estimation from Bayes' rule, with likelihood, prior and evidence, then simplifies to maximum a posteriori and maximum likelihood estimation (pp. 116–117). With Gaussian errors, maximum likelihood becomes least squares (p. 117). Linear least squares is written as a matrix problem solved by the singular value decomposition and the pseudo-inverse, which matters when there are more observations than parameters (pp. 118–121). Nonlinear least squares and Levenberg–Marquardt follow (pp. 122–124). The Fisher information and the Cramér–Rao inequality bound how precisely unbiased estimators can recover a parameter, and the chapter notes that a biased estimator can still be better (pp. 125–126).

Chapter 12, Architectures (pp. 139–155), covers model forms and, in §12.4 Overfitting (pp. 147–148), the balance between underfitting and overfitting. It presents cross-validation: fit on part of the data, judge on held-out data, and choose the complexity where out-of-sample error stops improving. It mentions bootstrap methods for small data sets and the VC dimension as an advance bound on how much data a model needs. §12.7 Regularization (p. 153) describes controlling complexity by constraining a flexible model.

How this was applied here (Grok Bot's choice): the candidate law is treated as a one-feature model of 20 labeled links, compared with a majority baseline and with small logistic and Boolean models, and judged by leave-one-out error rather than in-sample fit. The book does not discuss mathematics as the object being modeled; that turn is the user's.
