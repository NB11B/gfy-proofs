### Euler h = 1/4, 10 instances per n, step limit 400, wall cap 150 s

Each cell: median [Q1, Q3] (max). Step, precision and node statistics are over solved runs only; the last precision column is over all runs.

| n | solved | steps to certified solution | peak certification precision (bits) | live graph nodes | wall time (s) | float Euler steps, same rule | peak precision, all runs |
|---|---|---|---|---|---|---|---|
| 8 | 10/10 | 13 [8, 57/2] (91) | 32 [32, 56] (256) | 20323/2 [6191, 22502] (71744) | 9/50 [7/100, 41/50] (317/25) | 13 [8, 57/2] (91) | 32 [32, 56] (256) |
| 12 | 10/10 | 61/2 [55/4, 79/2] (76) | 48 [32, 64] (128) | 36163 [32687/2, 93641/2] (90735) | 7/5 [31/100, 251/100] (1263/100) | 61/2 [55/4, 79/2] (76) | 48 [32, 64] (128) |
| 16 | 9/10 | 39 [28, 45] (70) | 64 [32, 64] (128) | 62207 [44601, 71435] (111045) | 17/5 [37/25, 122/25] (72/5) | 39 [28, 45] (70) | 64 [32, 112] (256) |
| 20 | 9/10 | 27 [24, 31] (78) | 32 [32, 64] (128) | 53342 [47423, 61452] (155387) | 47/25 [69/50, 53/20] (1209/50) | 27 [24, 31] (78) | 48 [32, 64] (256) |
| 24 | 10/10 | 71/2 [24, 171/4] (93) | 64 [40, 64] (256) | 84963 [114667/2, 409031/4] (223300) | 449/100 [48/25, 673/100] (1333/25) | 71/2 [24, 171/4] (93) | 64 [40, 64] (256) |
| 28 | 8/10 | 65/2 [49/2, 203/4] (90) | 48 [32, 80] (256) | 90584 [136591/2, 566901/4] (250889) | 457/100 [109/50, 1513/100] (1444/25) | 65/2 [49/2, 203/4] (90) | 64 [32, 224] (256) |
| 32 | 8/10 | 36 [59/2, 117/2] (87) | 64 [56, 112] (256) | 231089/2 [93819, 748967/4] (277991) | 172/25 [104/25, 1223/50] (1518/25) | 36 [59/2, 117/2] (87) | 64 [64, 256] (256) |
| 40 | 7/10 | 49 [71/2, 125/2] (77) | 64 [64, 128] (128) | 196881 [142127, 248840] (308777) | 917/50 [171/20, 3617/100] (5661/100) | 49 [71/2, 125/2] (77) | 128 [64, 224] (256) |

#### Fits, h = 1/4

| cost | points | power fit: exponent b in c·n^b | R² (power) | exponential fit: base per variable | R² (exponential) |
|---|---|---|---|---|---|
| median steps (solved) | 8 | 55/93 | 508/785 | 451/439 | 165/307 |
| max steps (solved) | 8 | 4/469 | 1/523 | 1001/1000 | 2/333 |
| median peak precision bits (solved) | 8 | 316/911 | 295/792 | 426/419 | 297/875 |
| max peak precision bits (solved) | 8 | 15/763 | 1/1000 | 576/575 | 1/399 |
| median live nodes (solved) | 8 | 1136/707 | 356/383 | 857/794 | 140/167 |
| median wall seconds (solved) | 8 | 1984/821 | 101/114 | 156/139 | 655/812 |
| median nodes per step (solved) | 8 | 165/163 | 1 | 833/793 | 101/107 |

Per-run fits (each solved run is one point):

| cost | runs | power exponent | R² (power) | base per variable | R² (exponential) |
|---|---|---|---|---|---|
| steps | 71 | 23/40 | 125/717 | 37/36 | 117/781 |
| peak precision bits | 71 | 229/685 | 53/747 | 730/717 | 77/992 |
| live nodes | 71 | 1293/814 | 457/743 | 1053/974 | 142/253 |
| wall seconds | 71 | 1303/554 | 268/639 | 1086/967 | 169/437 |

Linear fit, peak precision bits vs n (per solved run): slope 1353/1000 bits per variable, R² 44/893.
Linear fit, log2(peak precision) vs steps (per solved run): slope 35/963 per step, R² 106/119.
Linear fit, peak precision bits vs steps (per solved run): slope 2029/895 bits per step, R² 130/161.

### Euler h = 1/2, first 8 instances per n, step limit 400, wall cap 150 s

Each cell: median [Q1, Q3] (max). Step, precision and node statistics are over solved runs only; the last precision column is over all runs.

| n | solved | steps to certified solution | peak certification precision (bits) | live graph nodes | wall time (s) | float Euler steps, same rule | peak precision, all runs |
|---|---|---|---|---|---|---|---|
| 8 | 7/8 | 7 [9/2, 29/2] (24) | 32 [32, 48] (64) | 5433 [3485, 11380] (18953) | 1/20 [3/100, 6/25] (31/50) | 7 [9/2, 29/2] (24) | 32 [32, 64] (128) |
| 16 | 5/8 | 21 [12, 21] (24) | 64 [32, 64] (64) | 33149 [19121, 33443] (38045) | 51/50 [29/100, 26/25] (133/100) | 21 [12, 21] (24) | 64 [56, 128] (128) |
| 24 | 6/8 | 13 [12, 17] (20) | 32 [32, 32] (64) | 30942 [28550, 80957/2] (47905) | 53/100 [23/50, 87/100] (7/5) | 13 [12, 17] (20) | 32 [32, 64] (128) |
| 32 | 5/8 | 19 [14, 20] (27) | 64 [32, 64] (64) | 60736 [44467, 64218] (86624) | 89/50 [41/50, 203/100] (189/50) | 19 [14, 20] (27) | 64 [56, 128] (128) |
| 40 | 4/8 | 39/2 [71/4, 43/2] (26) | 64 [56, 64] (64) | 155861/2 [70729, 344869/4] (104329) | 237/100 [48/25, 299/100] (22/5) | 39/2 [71/4, 43/2] (26) | 64 [64, 128] (128) |

#### Fits, h = 1/2

| cost | points | power fit: exponent b in c·n^b | R² (power) | exponential fit: base per variable | R² (exponential) |
|---|---|---|---|---|---|
| median steps (solved) | 5 | 288/521 | 487/827 | 831/811 | 372/821 |
| max steps (solved) | 5 | 1/21 | 53/773 | 865/862 | 94/651 |
| median peak precision bits (solved) | 5 | 62/177 | 219/637 | 815/801 | 1/3 |
| max peak precision bits (solved) | 5 | 0 | n/a | 1 | n/a |
| median live nodes (solved) | 5 | 1537/978 | 321/349 | 1077/1000 | 275/339 |
| median wall seconds (solved) | 5 | 949/428 | 589/705 | 1059/955 | 623/866 |
| median nodes per step (solved) | 5 | 645/634 | 1 | 1031/981 | 507/536 |

Per-run fits (each solved run is one point):

| cost | runs | power exponent | R² (power) | base per variable | R² (exponential) |
|---|---|---|---|---|---|
| steps | 27 | 229/484 | 4/17 | 133/130 | 28/141 |
| peak precision bits | 27 | 95/726 | 43/866 | 523/519 | 49/790 |
| live nodes | 27 | 1232/827 | 403/538 | 583/541 | 341/498 |
| wall seconds | 27 | 1681/842 | 401/668 | 535/484 | 96/175 |

Linear fit, peak precision bits vs n (per solved run): slope 28/79 bits per variable, R² 49/790.
Linear fit, log2(peak precision) vs steps (per solved run): slope 59/961 per step, R² 280/409.
Linear fit, peak precision bits vs steps (per solved run): slope 446/227 bits per step, R² 280/409.
