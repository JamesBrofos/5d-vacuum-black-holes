import BlackLens.FiveRodWindingChart

/-! Strict positivity of the positive-winding quartic on the possible negative jump interval. -/
namespace BlackLens.FiveRod.Winding.Positive
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false

def jumpQ (a b z m : ℝ) : ℝ :=
  a ^ 3 * b ^ 2 * z ^ 3 - a ^ 3 * b ^ 2 * z ^ 2 + a ^ 3 * b * z ^ 4 - 2 * a ^ 3 * b * z ^ 3 - a ^ 3 * b * z ^ 2 * m ^ 2 - 4 * a ^ 3 * b * z ^ 2 * m - 2 * a ^ 3 * b * z ^ 2 + a ^ 3 * z ^ 4 * m ^ 3 + 4 * a ^ 3 * z ^ 4 * m ^ 2 + 4 * a ^ 3 * z ^ 4 * m + 2 * a ^ 3 * z ^ 3 * m ^ 2 + 6 * a ^ 3 * z ^ 3 * m + 5 * a ^ 3 * z ^ 3 + a ^ 3 * z ^ 2 * m + a ^ 3 * z ^ 2 + a ^ 2 * b ^ 3 * z + a ^ 2 * b * z ^ 3 * m + a ^ 2 * b * z ^ 3 + a ^ 2 * b * z ^ 2 * m ^ 3 + 4 * a ^ 2 * b * z ^ 2 * m ^ 2 + 3 * a ^ 2 * b * z ^ 2 * m + a ^ 2 * b * z * m ^ 2 + 3 * a ^ 2 * b * z * m - a ^ 2 * b * z + 2 * a ^ 2 * z ^ 2 * m + 2 * a ^ 2 * z ^ 2 + 2 * a ^ 2 * z + a * b ^ 3 * z ^ 2 * m ^ 2 + 4 * a * b ^ 3 * z ^ 2 * m + 3 * a * b ^ 3 * z ^ 2 - a * b ^ 3 - a * b ^ 2 * z ^ 4 * m ^ 3 - 4 * a * b ^ 2 * z ^ 4 * m ^ 2 - 4 * a * b ^ 2 * z ^ 4 * m - 3 * a * b ^ 2 * z ^ 3 * m ^ 2 - 9 * a * b ^ 2 * z ^ 3 * m - 8 * a * b ^ 2 * z ^ 3 + a * b ^ 2 * z ^ 2 * m ^ 2 + a * b ^ 2 * z ^ 2 * m + 2 * a * b ^ 2 * z * m + 3 * a * b ^ 2 * z + a * b ^ 2 - a * b * z ^ 4 + 2 * a * b * z ^ 3 - a * b * z ^ 2 + a * b + a * z ^ 3 * m ^ 2 + 3 * a * z ^ 3 * m + 2 * a * z ^ 3 - a * z ^ 2 * m ^ 2 - 2 * a * z ^ 2 * m - 2 * a * z * m - 3 * a * z - a - b ^ 3 * z ^ 2 * m ^ 3 - 4 * b ^ 3 * z ^ 2 * m ^ 2 - 4 * b ^ 3 * z ^ 2 * m - 2 * b ^ 3 * z * m ^ 2 - 6 * b ^ 3 * z * m - 3 * b ^ 3 * z - b ^ 3 * m - 2 * b ^ 3 - 2 * b ^ 2 * z ^ 2 * m - 2 * b ^ 2 * z ^ 2 - 2 * b ^ 2 * z - b * z ^ 3 * m - b * z ^ 3 + b * z ^ 2 * m + b * z * m ^ 2 + 3 * b * z * m + 3 * b * z + b * m + 2 * b

private def part0 (a da b db w dw : ℝ) : ℝ :=
  (((((((((((((((4)*w + (16)*dw)*w + (24)*dw^2)*w + (16)*dw^3)*w + (4)*dw^4)*db)*b + (((((22)*w + (86)*dw)*w + (126)*dw^2)*w + (82)*dw^3)*w + (20)*dw^4)*db^2)*b + (((((46)*w + (179)*dw)*w + (261)*dw^2)*w + (169)*dw^3)*w + (41)*dw^4)*db^3)*b + (((((42)*w + (180)*dw)*w + (274)*dw^2)*w + (180)*dw^3)*w + (44)*dw^4)*db^4)*b + (((((12)*w + (91)*dw)*w + (156)*dw^2)*w + (105)*dw^3)*w + (26)*dw^4)*db^5)*b + (((((24)*dw)*w + (47)*dw^2)*w + (32)*dw^3)*w + (8)*dw^4)*db^6)*b + (((((3)*dw)*w + (6)*dw^2)*w + (4)*dw^3)*w + (1)*dw^4)*db^7)*b)*a + (((((((((((((16)*w + (60)*dw)*w + (84)*dw^2)*w + (52)*dw^3)*w + (12)*dw^4)*db)*b + (((((78)*w + (296)*dw)*w + (420)*dw^2)*w + (264)*dw^3)*w + (62)*dw^4)*db^2)*b + (((((148)*w + (568)*dw)*w + (834)*dw^2)*w + (546)*dw^3)*w + (132)*dw^4)*db^3)*b + (((((126)*w + (534)*dw)*w + (846)*dw^2)*w + (588)*dw^3)*w + (148)*dw^4)*db^4)*b + (((((40)*w + (254)*dw)*w + (465)*dw^2)*w + (347)*dw^3)*w + (92)*dw^4)*db^5)*b + (((((58)*dw)*w + (132)*dw^2)*w + (106)*dw^3)*w + (30)*dw^4)*db^6)*b + (((((6)*dw)*w + (15)*dw^2)*w + (13)*dw^3)*w + (4)*dw^4)*db^7)*b)*da)*a + (((((((((((((18)*w + (66)*dw)*w + (90)*dw^2)*w + (54)*dw^3)*w + (12)*dw^4)*db)*b + (((((78)*w + (302)*dw)*w + (434)*dw^2)*w + (274)*dw^3)*w + (64)*dw^4)*db^2)*b + (((((132)*w + (545)*dw)*w + (842)*dw^2)*w + (570)*dw^3)*w + (141)*dw^4)*db^3)*b + (((((102)*w + (484)*dw)*w + (837)*dw^2)*w + (620)*dw^3)*w + (164)*dw^4)*db^4)*b + (((((30)*w + (214)*dw)*w + (446)*dw^2)*w + (370)*dw^3)*w + (106)*dw^4)*db^5)*b + (((((42)*dw)*w + (119)*dw^2)*w + (114)*dw^3)*w + (36)*dw^4)*db^6)*b + (((((3)*dw)*w + (12)*dw^2)*w + (14)*dw^3)*w + (5)*dw^4)*db^7)*b)*da^2)*a + (((((((((((((6)*w + (22)*dw)*w + (30)*dw^2)*w + (18)*dw^3)*w + (4)*dw^4)*db)*b + (((((24)*w + (96)*dw)*w + (142)*dw^2)*w + (92)*dw^3)*w + (22)*dw^4)*db^2)*b + (((((36)*w + (164)*dw)*w + (271)*dw^2)*w + (193)*dw^3)*w + (50)*dw^4)*db^3)*b + (((((24)*w + (136)*dw)*w + (264)*dw^2)*w + (212)*dw^3)*w + (60)*dw^4)*db^4)*b + (((((6)*w + (54)*dw)*w + (136)*dw^2)*w + (128)*dw^3)*w + (40)*dw^4)*db^5)*b + (((((8)*dw)*w + (34)*dw^2)*w + (40)*dw^3)*w + (14)*dw^4)*db^6)*b + ((((3)*dw^2)*w + (5)*dw^3)*w + (2)*dw^4)*db^7)*b)*da^3

private def part1 (a da b db w dw : ℝ) : ℝ :=
  (((((((((((((((18)*w + (72)*dw)*w + (108)*dw^2)*w + (72)*dw^3)*w + (18)*dw^4)*db)*b + (((((95)*w + (376)*dw)*w + (558)*dw^2)*w + (368)*dw^3)*w + (91)*dw^4)*db^2)*b + (((((193)*w + (770)*dw)*w + (1150)*dw^2)*w + (762)*dw^3)*w + (189)*dw^4)*db^3)*b + (((((183)*w + (782)*dw)*w + (1213)*dw^2)*w + (820)*dw^3)*w + (206)*dw^4)*db^4)*b + (((((78)*w + (413)*dw)*w + (696)*dw^2)*w + (485)*dw^3)*w + (124)*dw^4)*db^5)*b + (((((12)*w + (110)*dw)*w + (209)*dw^2)*w + (150)*dw^3)*w + (39)*dw^4)*db^6)*b + (((((12)*dw)*w + (26)*dw^2)*w + (19)*dw^3)*w + (5)*dw^4)*db^7)*b)*a + (((((((((((((72)*w + (270)*dw)*w + (378)*dw^2)*w + (234)*dw^3)*w + (54)*dw^4)*db)*b + (((((339)*w + (1302)*dw)*w + (1868)*dw^2)*w + (1186)*dw^3)*w + (281)*dw^4)*db^2)*b + (((((622)*w + (2471)*dw)*w + (3703)*dw^2)*w + (2457)*dw^3)*w + (603)*dw^4)*db^3)*b + (((((535)*w + (2346)*dw)*w + (3781)*dw^2)*w + (2660)*dw^3)*w + (682)*dw^4)*db^4)*b + (((((208)*w + (1165)*dw)*w + (2106)*dw^2)*w + (1585)*dw^3)*w + (428)*dw^4)*db^5)*b + (((((28)*w + (286)*dw)*w + (609)*dw^2)*w + (492)*dw^3)*w + (141)*dw^4)*db^6)*b + (((((28)*dw)*w + (71)*dw^2)*w + (62)*dw^3)*w + (19)*dw^4)*db^7)*b)*da)*a + (((((((((((((81)*w + (297)*dw)*w + (405)*dw^2)*w + (243)*dw^3)*w + (54)*dw^4)*db)*b + (((((345)*w + (1344)*dw)*w + (1942)*dw^2)*w + (1232)*dw^3)*w + (289)*dw^4)*db^2)*b + (((((576)*w + (2423)*dw)*w + (3773)*dw^2)*w + (2565)*dw^3)*w + (639)*dw^4)*db^3)*b + (((((457)*w + (2198)*dw)*w + (3791)*dw^2)*w + (2800)*dw^3)*w + (746)*dw^4)*db^4)*b + (((((165)*w + (1038)*dw)*w + (2070)*dw^2)*w + (1685)*dw^3)*w + (484)*dw^4)*db^5)*b + (((((20)*w + (236)*dw)*w + (579)*dw^2)*w + (528)*dw^3)*w + (165)*dw^4)*db^6)*b + (((((20)*dw)*w + (64)*dw^2)*w + (67)*dw^3)*w + (23)*dw^4)*db^7)*b)*da^2)*a + (((((((((((((27)*w + (99)*dw)*w + (135)*dw^2)*w + (81)*dw^3)*w + (18)*dw^4)*db)*b + (((((108)*w + (432)*dw)*w + (639)*dw^2)*w + (414)*dw^3)*w + (99)*dw^4)*db^2)*b + (((((166)*w + (750)*dw)*w + (1229)*dw^2)*w + (870)*dw^3)*w + (225)*dw^4)*db^3)*b + (((((120)*w + (652)*dw)*w + (1222)*dw^2)*w + (960)*dw^3)*w + (270)*dw^4)*db^4)*b + (((((39)*w + (291)*dw)*w + (657)*dw^2)*w + (585)*dw^3)*w + (180)*dw^4)*db^5)*b + (((((4)*w + (60)*dw)*w + (179)*dw^2)*w + (186)*dw^3)*w + (63)*dw^4)*db^6)*b + (((((4)*dw)*w + (19)*dw^2)*w + (24)*dw^3)*w + (9)*dw^4)*db^7)*b)*da^3

private def part2 (a da b db w dw : ℝ) : ℝ :=
  (((((((((((((((32)*w + (128)*dw)*w + (192)*dw^2)*w + (128)*dw^3)*w + (32)*dw^4)*db)*b + (((((162)*w + (650)*dw)*w + (978)*dw^2)*w + (654)*dw^3)*w + (164)*dw^4)*db^2)*b + (((((319)*w + (1309)*dw)*w + (2007)*dw^2)*w + (1363)*dw^3)*w + (346)*dw^4)*db^3)*b + (((((303)*w + (1328)*dw)*w + (2125)*dw^2)*w + (1484)*dw^3)*w + (384)*dw^4)*db^4)*b + (((((138)*w + (710)*dw)*w + (1227)*dw^2)*w + (891)*dw^3)*w + (236)*dw^4)*db^5)*b + (((((24)*w + (188)*dw)*w + (368)*dw^2)*w + (280)*dw^3)*w + (76)*dw^4)*db^6)*b + (((((19)*dw)*w + (45)*dw^2)*w + (36)*dw^3)*w + (10)*dw^4)*db^7)*b)*a + (((((((((((((128)*w + (480)*dw)*w + (672)*dw^2)*w + (416)*dw^3)*w + (96)*dw^4)*db)*b + (((((582)*w + (2264)*dw)*w + (3286)*dw^2)*w + (2108)*dw^3)*w + (504)*dw^4)*db^2)*b + (((((1034)*w + (4246)*dw)*w + (6500)*dw^2)*w + (4380)*dw^3)*w + (1092)*dw^4)*db^3)*b + (((((886)*w + (4038)*dw)*w + (6668)*dw^2)*w + (4772)*dw^3)*w + (1248)*dw^4)*db^4)*b + (((((366)*w + (2044)*dw)*w + (3751)*dw^2)*w + (2873)*dw^3)*w + (792)*dw^4)*db^5)*b + (((((60)*w + (518)*dw)*w + (1100)*dw^2)*w + (906)*dw^3)*w + (264)*dw^4)*db^6)*b + (((((50)*dw)*w + (131)*dw^2)*w + (117)*dw^3)*w + (36)*dw^4)*db^7)*b)*da)*a + (((((((((((((144)*w + (528)*dw)*w + (720)*dw^2)*w + (432)*dw^3)*w + (96)*dw^4)*db)*b + (((((603)*w + (2364)*dw)*w + (3435)*dw^2)*w + (2190)*dw^3)*w + (516)*dw^4)*db^2)*b + (((((993)*w + (4249)*dw)*w + (6676)*dw^2)*w + (4566)*dw^3)*w + (1146)*dw^4)*db^3)*b + (((((797)*w + (3898)*dw)*w + (6757)*dw^2)*w + (5004)*dw^3)*w + (1344)*dw^4)*db^4)*b + (((((311)*w + (1908)*dw)*w + (3753)*dw^2)*w + (3036)*dw^3)*w + (876)*dw^4)*db^5)*b + (((((48)*w + (466)*dw)*w + (1084)*dw^2)*w + (966)*dw^3)*w + (300)*dw^4)*db^6)*b + (((((43)*dw)*w + (127)*dw^2)*w + (126)*dw^3)*w + (42)*dw^4)*db^7)*b)*da^2)*a + (((((((((((((48)*w + (176)*dw)*w + (240)*dw^2)*w + (144)*dw^3)*w + (32)*dw^4)*db)*b + (((((192)*w + (768)*dw)*w + (1136)*dw^2)*w + (736)*dw^3)*w + (176)*dw^4)*db^2)*b + (((((300)*w + (1348)*dw)*w + (2197)*dw^2)*w + (1549)*dw^3)*w + (400)*dw^4)*db^3)*b + (((((228)*w + (1208)*dw)*w + (2216)*dw^2)*w + (1716)*dw^3)*w + (480)*dw^4)*db^4)*b + (((((84)*w + (576)*dw)*w + (1226)*dw^2)*w + (1054)*dw^3)*w + (320)*dw^4)*db^5)*b + (((((12)*w + (136)*dw)*w + (352)*dw^2)*w + (340)*dw^3)*w + (112)*dw^4)*db^6)*b + (((((12)*dw)*w + (41)*dw^2)*w + (45)*dw^3)*w + (16)*dw^4)*db^7)*b)*da^3

private def part3 (a da b db w dw : ℝ) : ℝ :=
  (((((((((((((((28)*w + (112)*dw)*w + (168)*dw^2)*w + (112)*dw^3)*w + (28)*dw^4)*db)*b + (((((136)*w + (554)*dw)*w + (846)*dw^2)*w + (574)*dw^3)*w + (146)*dw^4)*db^2)*b + (((((259)*w + (1097)*dw)*w + (1731)*dw^2)*w + (1207)*dw^3)*w + (314)*dw^4)*db^3)*b + (((((241)*w + (1104)*dw)*w + (1839)*dw^2)*w + (1332)*dw^3)*w + (356)*dw^4)*db^4)*b + (((((109)*w + (588)*dw)*w + (1068)*dw^2)*w + (813)*dw^3)*w + (224)*dw^4)*db^5)*b + (((((19)*w + (154)*dw)*w + (321)*dw^2)*w + (260)*dw^3)*w + (74)*dw^4)*db^6)*b + (((((15)*dw)*w + (39)*dw^2)*w + (34)*dw^3)*w + (10)*dw^4)*db^7)*b)*a + (((((((((((((112)*w + (420)*dw)*w + (588)*dw^2)*w + (364)*dw^3)*w + (84)*dw^4)*db)*b + (((((492)*w + (1940)*dw)*w + (2850)*dw^2)*w + (1848)*dw^3)*w + (446)*dw^4)*db^2)*b + (((((848)*w + (3594)*dw)*w + (5626)*dw^2)*w + (3858)*dw^3)*w + (978)*dw^4)*db^3)*b + (((((717)*w + (3406)*dw)*w + (5791)*dw^2)*w + (4236)*dw^3)*w + (1132)*dw^4)*db^4)*b + (((((300)*w + (1733)*dw)*w + (3282)*dw^2)*w + (2579)*dw^3)*w + (728)*dw^4)*db^5)*b + (((((51)*w + (444)*dw)*w + (973)*dw^2)*w + (826)*dw^3)*w + (246)*dw^4)*db^6)*b + (((((43)*dw)*w + (118)*dw^2)*w + (109)*dw^3)*w + (34)*dw^4)*db^7)*b)*da)*a + (((((((((((((126)*w + (462)*dw)*w + (630)*dw^2)*w + (378)*dw^3)*w + (84)*dw^4)*db)*b + (((((519)*w + (2048)*dw)*w + (2993)*dw^2)*w + (1918)*dw^3)*w + (454)*dw^4)*db^2)*b + (((((843)*w + (3664)*dw)*w + (5815)*dw^2)*w + (4008)*dw^3)*w + (1014)*dw^4)*db^3)*b + (((((677)*w + (3374)*dw)*w + (5912)*dw^2)*w + (4412)*dw^3)*w + (1196)*dw^4)*db^4)*b + (((((272)*w + (1679)*dw)*w + (3320)*dw^2)*w + (2698)*dw^3)*w + (784)*dw^4)*db^5)*b + (((((45)*w + (424)*dw)*w + (979)*dw^2)*w + (870)*dw^3)*w + (270)*dw^4)*db^6)*b + (((((41)*dw)*w + (119)*dw^2)*w + (116)*dw^3)*w + (38)*dw^4)*db^7)*b)*da^2)*a + (((((((((((((42)*w + (154)*dw)*w + (210)*dw^2)*w + (126)*dw^3)*w + (28)*dw^4)*db)*b + (((((168)*w + (672)*dw)*w + (994)*dw^2)*w + (644)*dw^3)*w + (154)*dw^4)*db^2)*b + (((((265)*w + (1187)*dw)*w + (1929)*dw^2)*w + (1357)*dw^3)*w + (350)*dw^4)*db^3)*b + (((((207)*w + (1082)*dw)*w + (1963)*dw^2)*w + (1508)*dw^3)*w + (420)*dw^4)*db^4)*b + (((((81)*w + (534)*dw)*w + (1105)*dw^2)*w + (932)*dw^3)*w + (280)*dw^4)*db^5)*b + (((((13)*w + (134)*dw)*w + (327)*dw^2)*w + (304)*dw^3)*w + (98)*dw^4)*db^6)*b + (((((13)*dw)*w + (40)*dw^2)*w + (41)*dw^3)*w + (14)*dw^4)*db^7)*b)*da^3

private def part4 (a da b db w dw : ℝ) : ℝ :=
  (((((((((((((((12)*w + (48)*dw)*w + (72)*dw^2)*w + (48)*dw^3)*w + (12)*dw^4)*db)*b + (((((56)*w + (232)*dw)*w + (360)*dw^2)*w + (248)*dw^3)*w + (64)*dw^4)*db^2)*b + (((((103)*w + (452)*dw)*w + (736)*dw^2)*w + (528)*dw^3)*w + (141)*dw^4)*db^3)*b + (((((93)*w + (450)*dw)*w + (785)*dw^2)*w + (592)*dw^3)*w + (164)*dw^4)*db^4)*b + (((((41)*w + (238)*dw)*w + (459)*dw^2)*w + (368)*dw^3)*w + (106)*dw^4)*db^5)*b + (((((7)*w + (62)*dw)*w + (139)*dw^2)*w + (120)*dw^3)*w + (36)*dw^4)*db^6)*b + (((((6)*dw)*w + (17)*dw^2)*w + (16)*dw^3)*w + (5)*dw^4)*db^7)*b)*a + (((((((((((((48)*w + (180)*dw)*w + (252)*dw^2)*w + (156)*dw^3)*w + (36)*dw^4)*db)*b + (((((204)*w + (816)*dw)*w + (1214)*dw^2)*w + (796)*dw^3)*w + (194)*dw^4)*db^2)*b + (((((342)*w + (1494)*dw)*w + (2394)*dw^2)*w + (1674)*dw^3)*w + (432)*dw^4)*db^3)*b + (((((284)*w + (1408)*dw)*w + (2472)*dw^2)*w + (1856)*dw^3)*w + (508)*dw^4)*db^4)*b + (((((118)*w + (716)*dw)*w + (1410)*dw^2)*w + (1144)*dw^3)*w + (332)*dw^4)*db^5)*b + (((((20)*w + (184)*dw)*w + (422)*dw^2)*w + (372)*dw^3)*w + (114)*dw^4)*db^6)*b + (((((18)*dw)*w + (52)*dw^2)*w + (50)*dw^3)*w + (16)*dw^4)*db^7)*b)*da)*a + (((((((((((((54)*w + (198)*dw)*w + (270)*dw^2)*w + (162)*dw^3)*w + (36)*dw^4)*db)*b + (((((219)*w + (870)*dw)*w + (1279)*dw^2)*w + (824)*dw^3)*w + (196)*dw^4)*db^2)*b + (((((351)*w + (1548)*dw)*w + (2484)*dw^2)*w + (1728)*dw^3)*w + (441)*dw^4)*db^3)*b + (((((280)*w + (1424)*dw)*w + (2532)*dw^2)*w + (1912)*dw^3)*w + (524)*dw^4)*db^4)*b + (((((113)*w + (712)*dw)*w + (1431)*dw^2)*w + (1178)*dw^3)*w + (346)*dw^4)*db^5)*b + (((((19)*w + (182)*dw)*w + (427)*dw^2)*w + (384)*dw^3)*w + (120)*dw^4)*db^6)*b + (((((18)*dw)*w + (53)*dw^2)*w + (52)*dw^3)*w + (17)*dw^4)*db^7)*b)*da^2)*a + (((((((((((((18)*w + (66)*dw)*w + (90)*dw^2)*w + (54)*dw^3)*w + (12)*dw^4)*db)*b + (((((72)*w + (288)*dw)*w + (426)*dw^2)*w + (276)*dw^3)*w + (66)*dw^4)*db^2)*b + (((((114)*w + (510)*dw)*w + (828)*dw^2)*w + (582)*dw^3)*w + (150)*dw^4)*db^3)*b + (((((90)*w + (468)*dw)*w + (846)*dw^2)*w + (648)*dw^3)*w + (180)*dw^4)*db^4)*b + (((((36)*w + (234)*dw)*w + (480)*dw^2)*w + (402)*dw^3)*w + (120)*dw^4)*db^5)*b + (((((6)*w + (60)*dw)*w + (144)*dw^2)*w + (132)*dw^3)*w + (42)*dw^4)*db^6)*b + (((((6)*dw)*w + (18)*dw^2)*w + (18)*dw^3)*w + (6)*dw^4)*db^7)*b)*da^3

private def part5 (a da b db w dw : ℝ) : ℝ :=
  (((((((((((((((2)*w + (8)*dw)*w + (12)*dw^2)*w + (8)*dw^3)*w + (2)*dw^4)*db)*b + (((((9)*w + (38)*dw)*w + (60)*dw^2)*w + (42)*dw^3)*w + (11)*dw^4)*db^2)*b + (((((16)*w + (73)*dw)*w + (123)*dw^2)*w + (91)*dw^3)*w + (25)*dw^4)*db^3)*b + (((((14)*w + (72)*dw)*w + (132)*dw^2)*w + (104)*dw^3)*w + (30)*dw^4)*db^4)*b + (((((6)*w + (38)*dw)*w + (78)*dw^2)*w + (66)*dw^3)*w + (20)*dw^4)*db^5)*b + (((((1)*w + (10)*dw)*w + (24)*dw^2)*w + (22)*dw^3)*w + (7)*dw^4)*db^6)*b + (((((1)*dw)*w + (3)*dw^2)*w + (3)*dw^3)*w + (1)*dw^4)*db^7)*b)*a + (((((((((((((8)*w + (30)*dw)*w + (42)*dw^2)*w + (26)*dw^3)*w + (6)*dw^4)*db)*b + (((((33)*w + (134)*dw)*w + (202)*dw^2)*w + (134)*dw^3)*w + (33)*dw^4)*db^2)*b + (((((54)*w + (243)*dw)*w + (399)*dw^2)*w + (285)*dw^3)*w + (75)*dw^4)*db^3)*b + (((((44)*w + (228)*dw)*w + (414)*dw^2)*w + (320)*dw^3)*w + (90)*dw^4)*db^4)*b + (((((18)*w + (116)*dw)*w + (238)*dw^2)*w + (200)*dw^3)*w + (60)*dw^4)*db^5)*b + (((((3)*w + (30)*dw)*w + (72)*dw^2)*w + (66)*dw^3)*w + (21)*dw^4)*db^6)*b + (((((3)*dw)*w + (9)*dw^2)*w + (9)*dw^3)*w + (3)*dw^4)*db^7)*b)*da)*a + (((((((((((((9)*w + (33)*dw)*w + (45)*dw^2)*w + (27)*dw^3)*w + (6)*dw^4)*db)*b + (((((36)*w + (144)*dw)*w + (213)*dw^2)*w + (138)*dw^3)*w + (33)*dw^4)*db^2)*b + (((((57)*w + (255)*dw)*w + (414)*dw^2)*w + (291)*dw^3)*w + (75)*dw^4)*db^3)*b + (((((45)*w + (234)*dw)*w + (423)*dw^2)*w + (324)*dw^3)*w + (90)*dw^4)*db^4)*b + (((((18)*w + (117)*dw)*w + (240)*dw^2)*w + (201)*dw^3)*w + (60)*dw^4)*db^5)*b + (((((3)*w + (30)*dw)*w + (72)*dw^2)*w + (66)*dw^3)*w + (21)*dw^4)*db^6)*b + (((((3)*dw)*w + (9)*dw^2)*w + (9)*dw^3)*w + (3)*dw^4)*db^7)*b)*da^2)*a + (((((((((((((3)*w + (11)*dw)*w + (15)*dw^2)*w + (9)*dw^3)*w + (2)*dw^4)*db)*b + (((((12)*w + (48)*dw)*w + (71)*dw^2)*w + (46)*dw^3)*w + (11)*dw^4)*db^2)*b + (((((19)*w + (85)*dw)*w + (138)*dw^2)*w + (97)*dw^3)*w + (25)*dw^4)*db^3)*b + (((((15)*w + (78)*dw)*w + (141)*dw^2)*w + (108)*dw^3)*w + (30)*dw^4)*db^4)*b + (((((6)*w + (39)*dw)*w + (80)*dw^2)*w + (67)*dw^3)*w + (20)*dw^4)*db^5)*b + (((((1)*w + (10)*dw)*w + (24)*dw^2)*w + (22)*dw^3)*w + (7)*dw^4)*db^6)*b + (((((1)*dw)*w + (3)*dw^2)*w + (3)*dw^3)*w + (1)*dw^4)*db^7)*b)*da^3

private def positiveQ (a da b db w dw m : ℝ) :=
  (part0 a da b db w dw)*m^0 + (part1 a da b db w dw)*m^1 + (part2 a da b db w dw)*m^2 + (part3 a da b db w dw)*m^3 + (part4 a da b db w dw)*m^4 + (part5 a da b db w dw)*m^5

private theorem sign (m a b z : ℝ) (hm : 0≤m) (ha : 0<a) (hab : a<b) (hb : b<1)
    (hz : z<0) (hchart : 0<horizonNum (m+2) b z) : 0<jumpQ a b z m := by
  let w := -(m+1)*z
  let dw := 1-b+(m+1)*z
  have hda := sub_pos.mpr hab
  have hdb := sub_pos.mpr hb
  have bp := ha.trans hab
  have mp : 0<m+1 := by linarith
  have hw : 0<w := mul_pos_of_neg_of_neg (neg_neg_of_pos mp) hz
  have hdw : 0<dw := by
    unfold horizonNum at hchart
    dsimp [dw]
    linarith
  have pos0 : 0<part0 a (b-a) b (1-b) w dw := by unfold part0; positivity
  have pos1 : 0<part1 a (b-a) b (1-b) w dw := by unfold part1; positivity
  have pos2 : 0<part2 a (b-a) b (1-b) w dw := by unfold part2; positivity
  have pos3 : 0<part3 a (b-a) b (1-b) w dw := by unfold part3; positivity
  have pos4 : 0<part4 a (b-a) b (1-b) w dw := by unfold part4; positivity
  have pos5 : 0<part5 a (b-a) b (1-b) w dw := by unfold part5; positivity
  have positive : 0<positiveQ a (b-a) b (1-b) w dw m := by unfold positiveQ; positivity
  have id : b^3*(1-b)^4*(1+m)^4*jumpQ a b z m=positiveQ a (b-a) b (1-b) w dw m := by
    unfold w dw positiveQ jumpQ part0 part1 part2 part3 part4 part5
    ring
  rw [← id] at positive
  exact pos_of_mul_pos_right positive (by positivity)

private theorem clearQuartic (m a b z : ℝ) :
    let n := m+2
    let l := n*lengthScale a b z
    let d := dNum a b z
    let e := eNum a b z
    let Y := yNum n a b z
    let u := a*Y*z
    spatial l n (n*d) (n*e) (n*Y) (n*u) (u-d) (n*e*z) a b z =
      b*(-horizonNum n b z)*delta a b z*n^2*a^2*(a-b)^2*(a+b)^2*jumpQ a b z m := by
  unfold spatial lengthScale dNum eNum yNum horizonNum delta jumpQ
  ring

theorem jump_pos (m : ℝ) (c : Axes) (a b z : ℝ) (hm : 0≤m)
    (H : JointAxes (m+2) c a b z) : 0<z := by
  have bp := H.apos.trans H.increasing
  have npos : 0<m+2 := by linarith
  have S := spatial_zero _ c a b z H
  rcases lt_trichotomy z 0 with hz|hzero|hz
  · have eq := spatial_scale ((m+2)*lengthScale a b z) (m+2) c.d c.e c.Y (c.u (m+2)) c.x c.t a b z
    rw [S,mul_zero] at eq
    obtain ⟨d,e,y,u,x,t⟩ := scaled_axes _ c a b z H
    rw [d,e,y,u,x,t] at eq
    have bad := (clearQuartic m a b z).symm.trans eq
    have nh := (horizonNum_pos _ c a b z H).ne'
    have ab := (sub_neg.mpr H.increasing).ne
    have delta0 := (delta_pos H.apos H.increasing z).ne'
    have qpos := sign m a b z hm H.apos H.increasing H.bone hz (horizonNum_pos _ c a b z H)
    have nz : b*(-horizonNum (m+2) b z)*delta a b z*(m+2)^2*a^2*(a-b)^2*(a+b)^2 ≠0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        bp.ne' (neg_ne_zero.mpr nh)) delta0) (pow_ne_zero 2 npos.ne'))
        (pow_ne_zero 2 H.apos.ne')) (pow_ne_zero 2 ab)) (pow_ne_zero 2 (add_pos H.apos bp).ne')
    exact False.elim ((mul_ne_zero nz qpos.ne') bad)
  · subst z
    have u : c.u (m+2)=0 := by simpa using H.ucoord
    have y := horizon_coord _ c a b 0 H
    norm_num [delta,horizonNum] at y
    have inner := H.innerValue
    unfold Axes.innerLower at inner
    rw [u,zero_mul,zero_add] at inner
    have x : (m+2)*c.x = -c.d := by unfold Axes.u at u; linarith
    have aY : a*c.Y=(m+2)*c.e := by
      apply mul_left_cancel₀ (show c.d*c.Y≠0 from mul_ne_zero H.inner.ne' (add_pos H.horizon H.inner).ne')
      linear_combination (m+2)*inner + a*c.Y^2*x
    have left := mul_pos (sub_pos.mpr H.increasing) (add_pos H.horizon H.inner)
    change 0<(b-a)*c.Y at left
    have r := H.outer
    have bpos := mul_pos bp r
    have mpos := mul_nonneg hm r.le
    exfalso
    nlinarith only [left,aY,y,bpos,mpos,r]
  · exact hz

#print axioms jump_pos
end BlackLens.FiveRod.Winding.Positive
