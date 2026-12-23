-- ABOUTME: Unified aggregator importing all 13 Title modules (T01..T13) of Legea 227/2015 (Codul fiscal).
-- ABOUTME: Exports balanced 645-article corpus13, per-Title lists, all internal refs, and certified portal defects.

import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T01
import RoFiscal.Corpus.CF.T02
import RoFiscal.Corpus.CF.T03
import RoFiscal.Corpus.CF.T04
import RoFiscal.Corpus.CF.T05
import RoFiscal.Corpus.CF.T06
import RoFiscal.Corpus.CF.T07
import RoFiscal.Corpus.CF.T08
import RoFiscal.Corpus.CF.T09
import RoFiscal.Corpus.CF.T10
import RoFiscal.Corpus.CF.T11
import RoFiscal.Corpus.CF.T12
import RoFiscal.Corpus.CF.T13

namespace RoFiscal.Generated.CF.All

open RoFiscal.Core
open RoFiscal.Corpus

/-- Snapshot date: 2026-12-10 (source: legislatie.just.ro/Public/DetaliiDocument/171282). -/
def snapshotDay : Day := ymd 2026 12 10

/-- Raw HTML SHA-256 (d61055e7bd9d2efb8bfb8fe77b584ea10e47e576bc6d8fbb8ac2548b8a630a23) as GMP Nat literal. -/
def rawHtmlSha256 : Nat := 96823812046011303248251529629357413007251355407323353141949851516328850164259

/-- All 13 per-Title balanced BSTs in statutory Title order (Titlul I .. Titlul XI). -/
def titleTrees : List (Nat × ATree) := [
  (1, T01.tree),
  (2, T02.tree),
  (3, T03.tree),
  (4, T04.tree),
  (5, T05.tree),
  (6, T06.tree),
  (7, T07.tree),
  (8, T08.tree),
  (9, T09.tree),
  (10, T10.tree),
  (11, T11.tree),
  (12, T12.tree),
  (13, T13.tree)
]

/-- Exact per-Title article counts computed directly from the 13 Title BSTs. -/
def titleArticleCounts : List (Nat × Nat) :=
  titleTrees.map fun (i, t) => (i, t.count)

/-- Unified balanced BST of all 645 articles. Art. 18^1 (IMCA) applies until 31 December 2026 or a modified FY ending in 2027,
    Art. 46^1 (bank turnover) until 31 December 2028, Art. 46^2 (ICAS) from FY 2025 until 31 December 2028 or a modified FY ending in 2029,
    and Titlul X (construction tax) to fiscal years that start until 2028. -/
def corpus13 : ATree :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf T01.a_100 .leaf) T01.a_200 .leaf) T01.a_300 (.node (.node .leaf T01.a_400 .leaf) T01.a_500 .leaf)) T01.a_600 (.node (.node (.node .leaf T01.a_700 .leaf) T01.a_800 .leaf) T01.a_801 (.node .leaf T01.a_900 .leaf))) T01.a_1000 (.node (.node (.node (.node .leaf T01.a_1100 .leaf) T01.a_1200 .leaf) T02.a_1300 (.node .leaf T02.a_1400 .leaf)) T02.a_1500 (.node (.node (.node .leaf T02.a_1600 .leaf) T02.a_1700 .leaf) T02.a_1800 (.node .leaf T02.a_1801 .leaf)))) T02.a_1802 (.node (.node (.node (.node (.node .leaf T02.a_1803 .leaf) T02.a_1900 .leaf) T02.a_2000 (.node .leaf T02.a_2001 .leaf)) T02.a_2100 (.node (.node (.node .leaf T02.a_2200 .leaf) T02.a_2201 .leaf) T02.a_2300 (.node .leaf T02.a_2400 .leaf))) T02.a_2500 (.node (.node (.node (.node .leaf T02.a_2501 .leaf) T02.a_2600 .leaf) T02.a_2700 (.node .leaf T02.a_2800 .leaf)) T02.a_2900 (.node (.node (.node .leaf T02.a_3000 .leaf) T02.a_3100 .leaf) T02.a_3200 (.node .leaf T02.a_3300 .leaf))))) T02.a_3400 (.node (.node (.node (.node (.node (.node .leaf T02.a_3500 .leaf) T02.a_3600 .leaf) T02.a_3700 (.node .leaf T02.a_3800 .leaf)) T02.a_3900 (.node (.node (.node .leaf T02.a_4000 .leaf) T02.a_4001 .leaf) T02.a_4002 (.node .leaf T02.a_4003 .leaf))) T02.a_4004 (.node (.node (.node (.node .leaf T02.a_4005 .leaf) T02.a_4006 .leaf) T02.a_4007 (.node .leaf T02.a_4008 .leaf)) T02.a_4009 (.node (.node (.node .leaf T02.a_4010 .leaf) T02.a_4100 .leaf) T02.a_4200 (.node .leaf T02.a_4201 .leaf)))) T02.a_4202 (.node (.node (.node (.node (.node .leaf T02.a_4203 .leaf) T02.a_4204 .leaf) T02.a_4205 (.node .leaf T02.a_4206 .leaf)) T02.a_4207 (.node (.node (.node .leaf T02.a_4208 .leaf) T02.a_4209 .leaf) T02.a_4210 (.node .leaf T02.a_4211 .leaf))) T02.a_4300 (.node (.node (.node (.node .leaf T02.a_4400 .leaf) T02.a_4500 .leaf) T02.a_4600 (.node .leaf T03.a_4601 .leaf)) T03.a_4602 (.node (.node (.node .leaf T04.a_4700 .leaf) T04.a_4800 .leaf) T04.a_4900 (.node .leaf T04.a_5000 .leaf)))))) T04.a_5100 (.node (.node (.node (.node (.node (.node (.node .leaf T04.a_5200 .leaf) T04.a_5300 .leaf) T04.a_5400 (.node (.node .leaf T04.a_5401 .leaf) T04.a_5500 .leaf)) T04.a_5600 (.node (.node (.node .leaf T04.a_5700 .leaf) T05.a_5800 .leaf) T05.a_5900 (.node .leaf T05.a_6000 .leaf))) T05.a_6001 (.node (.node (.node (.node .leaf T05.a_6100 .leaf) T05.a_6200 .leaf) T05.a_6300 (.node .leaf T05.a_6400 .leaf)) T05.a_6500 (.node (.node (.node .leaf T05.a_6600 .leaf) T05.a_6700 .leaf) T05.a_6701 (.node .leaf T05.a_6800 .leaf)))) T05.a_6801 (.node (.node (.node (.node (.node .leaf T05.a_6802 .leaf) T05.a_6803 .leaf) T05.a_6900 (.node .leaf T05.a_6901 .leaf)) T05.a_6902 (.node (.node (.node .leaf T05.a_6903 .leaf) T05.a_7000 .leaf) T05.a_7100 (.node .leaf T05.a_7200 .leaf))) T05.a_7201 (.node (.node (.node (.node .leaf T05.a_7300 .leaf) T05.a_7400 .leaf) T05.a_7500 (.node .leaf T05.a_7600 .leaf)) T05.a_7700 (.node (.node (.node .leaf T05.a_7800 .leaf) T05.a_7900 .leaf) T05.a_8000 (.node .leaf T05.a_8100 .leaf))))) T05.a_8200 (.node (.node (.node (.node (.node (.node .leaf T05.a_8300 .leaf) T05.a_8400 .leaf) T05.a_8401 (.node .leaf T05.a_8500 .leaf)) T05.a_8600 (.node (.node (.node .leaf T05.a_8700 .leaf) T05.a_8800 .leaf) T05.a_8900 (.node .leaf T05.a_9000 .leaf))) T05.a_9100 (.node (.node (.node (.node .leaf T05.a_9200 .leaf) T05.a_9300 .leaf) T05.a_9400 (.node .leaf T05.a_9500 .leaf)) T05.a_9501 (.node (.node (.node .leaf T05.a_9600 .leaf) T05.a_9601 .leaf) T05.a_9700 (.node .leaf T05.a_9701 .leaf)))) T05.a_9800 (.node (.node (.node (.node (.node .leaf T05.a_9900 .leaf) T05.a_10000 .leaf) T05.a_10100 (.node .leaf T05.a_10101 .leaf)) T05.a_10200 (.node (.node (.node .leaf T05.a_10300 .leaf) T05.a_10400 .leaf) T05.a_10500 (.node .leaf T05.a_10600 .leaf))) T05.a_10700 (.node (.node (.node (.node .leaf T05.a_10800 .leaf) T05.a_10900 .leaf) T05.a_11000 (.node .leaf T05.a_11100 .leaf)) T05.a_11200 (.node (.node (.node .leaf T05.a_11300 .leaf) T05.a_11400 .leaf) T05.a_11500 (.node .leaf T05.a_11600 .leaf))))))) T05.a_11700 (.node (.node (.node (.node (.node (.node (.node (.node .leaf T05.a_11800 .leaf) T05.a_11900 .leaf) T05.a_12000 (.node (.node .leaf T05.a_12001 .leaf) T05.a_12100 .leaf)) T05.a_12200 (.node (.node (.node .leaf T05.a_12300 .leaf) T05.a_12301 .leaf) T05.a_12400 (.node .leaf T05.a_12500 .leaf))) T05.a_12600 (.node (.node (.node (.node .leaf T05.a_12700 .leaf) T05.a_12800 .leaf) T05.a_12900 (.node .leaf T05.a_13000 .leaf)) T05.a_13100 (.node (.node (.node .leaf T05.a_13200 .leaf) T05.a_13300 .leaf) T05.a_13400 (.node .leaf T06.a_13500 .leaf)))) T06.a_13501 (.node (.node (.node (.node (.node .leaf T06.a_13502 .leaf) T06.a_13600 .leaf) T06.a_13700 (.node .leaf T06.a_13800 .leaf)) T06.a_13801 (.node (.node (.node .leaf T06.a_13802 .leaf) T06.a_13803 .leaf) T06.a_13804 (.node .leaf T06.a_13805 .leaf))) T06.a_13900 (.node (.node (.node (.node .leaf T06.a_13901 .leaf) T06.a_14000 .leaf) T06.a_14100 (.node .leaf T06.a_14200 .leaf)) T06.a_14300 (.node (.node (.node .leaf T06.a_14400 .leaf) T06.a_14500 .leaf) T06.a_14600 (.node .leaf T06.a_14700 .leaf))))) T06.a_14701 (.node (.node (.node (.node (.node (.node .leaf T06.a_14800 .leaf) T06.a_14900 .leaf) T06.a_15000 (.node .leaf T06.a_15100 .leaf)) T06.a_15200 (.node (.node (.node .leaf T06.a_15300 .leaf) T06.a_15400 .leaf) T06.a_15500 (.node .leaf T06.a_15600 .leaf))) T06.a_15700 (.node (.node (.node (.node .leaf T06.a_15701 .leaf) T06.a_15702 .leaf) T06.a_15703 (.node .leaf T06.a_15704 .leaf)) T06.a_15705 (.node (.node (.node .leaf T06.a_15706 .leaf) T06.a_15707 .leaf) T06.a_15708 (.node .leaf T06.a_15709 .leaf)))) T06.a_15800 (.node (.node (.node (.node (.node .leaf T06.a_15900 .leaf) T06.a_16000 .leaf) T06.a_16100 (.node .leaf T06.a_16200 .leaf)) T06.a_16300 (.node (.node (.node .leaf T06.a_16400 .leaf) T06.a_16500 .leaf) T06.a_16600 (.node .leaf T06.a_16700 .leaf))) T06.a_16800 (.node (.node (.node (.node .leaf T06.a_16900 .leaf) T06.a_16901 .leaf) T06.a_16902 (.node .leaf T06.a_17000 .leaf)) T06.a_17100 (.node (.node (.node .leaf T06.a_17200 .leaf) T06.a_17300 .leaf) T06.a_17400 (.node .leaf T06.a_17401 .leaf)))))) T06.a_17500 (.node (.node (.node (.node (.node (.node (.node .leaf T06.a_17600 .leaf) T06.a_17700 .leaf) T06.a_17800 (.node .leaf T06.a_17900 .leaf)) T06.a_18000 (.node (.node (.node .leaf T06.a_18100 .leaf) T06.a_18200 .leaf) T06.a_18201 (.node .leaf T06.a_18300 .leaf))) T06.a_18400 (.node (.node (.node (.node .leaf T06.a_18500 .leaf) T06.a_18600 .leaf) T06.a_18700 (.node .leaf T06.a_18800 .leaf)) T06.a_18900 (.node (.node (.node .leaf T06.a_19000 .leaf) T06.a_19100 .leaf) T06.a_19200 (.node .leaf T06.a_19300 .leaf)))) T06.a_19400 (.node (.node (.node (.node (.node .leaf T06.a_19500 .leaf) T06.a_19600 .leaf) T06.a_19700 (.node .leaf T06.a_19800 .leaf)) T06.a_19900 (.node (.node (.node .leaf T06.a_20000 .leaf) T06.a_20100 .leaf) T06.a_20200 (.node .leaf T06.a_20300 .leaf))) T06.a_20400 (.node (.node (.node (.node .leaf T06.a_20500 .leaf) T06.a_20600 .leaf) T06.a_20700 (.node .leaf T06.a_20800 .leaf)) T06.a_20900 (.node (.node (.node .leaf T06.a_21000 .leaf) T06.a_21100 .leaf) T06.a_21200 (.node .leaf T06.a_21300 .leaf))))) T06.a_21400 (.node (.node (.node (.node (.node (.node .leaf T06.a_21500 .leaf) T06.a_21600 .leaf) T06.a_21700 (.node .leaf T06.a_21800 .leaf)) T06.a_21900 (.node (.node (.node .leaf T06.a_22000 .leaf) T06.a_22001 .leaf) T06.a_22002 (.node .leaf T06.a_22003 .leaf))) T06.a_22004 (.node (.node (.node (.node .leaf T06.a_22005 .leaf) T06.a_22006 .leaf) T06.a_22007 (.node .leaf T06.a_22008 .leaf)) T07.a_22100 (.node (.node (.node .leaf T07.a_22200 .leaf) T07.a_22300 .leaf) T07.a_22400 (.node .leaf T07.a_22500 .leaf)))) T07.a_22600 (.node (.node (.node (.node (.node .leaf T07.a_22700 .leaf) T07.a_22800 .leaf) T07.a_22900 (.node .leaf T07.a_23000 .leaf)) T07.a_23100 (.node (.node (.node .leaf T07.a_23200 .leaf) T07.a_23300 .leaf) T07.a_23400 (.node .leaf T07.a_23500 .leaf))) T07.a_23600 (.node (.node (.node (.node .leaf T07.a_23700 .leaf) T07.a_23800 .leaf) T07.a_23900 (.node .leaf T07.a_24000 .leaf)) T07.a_24100 (.node (.node (.node .leaf T07.a_24200 .leaf) T07.a_24300 .leaf) T07.a_24400 (.node .leaf T07.a_24500 .leaf)))))))) T07.a_24600 (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf T07.a_24700 .leaf) T07.a_24800 .leaf) T07.a_24900 (.node (.node .leaf T07.a_25000 .leaf) T07.a_25100 .leaf)) T07.a_25200 (.node (.node (.node .leaf T07.a_25300 .leaf) T07.a_25400 .leaf) T07.a_25500 (.node .leaf T07.a_25600 .leaf))) T07.a_25700 (.node (.node (.node (.node .leaf T07.a_25800 .leaf) T07.a_25900 .leaf) T07.a_26000 (.node .leaf T07.a_26100 .leaf)) T07.a_26200 (.node (.node (.node .leaf T07.a_26300 .leaf) T07.a_26400 .leaf) T08.a_26500 (.node .leaf T08.a_26600 .leaf)))) T08.a_26700 (.node (.node (.node (.node (.node .leaf T08.a_26800 .leaf) T08.a_26900 .leaf) T08.a_27000 (.node .leaf T08.a_27001 .leaf)) T08.a_27100 (.node (.node (.node .leaf T08.a_27200 .leaf) T08.a_27300 .leaf) T08.a_27400 (.node .leaf T08.a_27401 .leaf))) T08.a_27500 (.node (.node (.node (.node .leaf T08.a_27600 .leaf) T08.a_27700 .leaf) T08.a_27800 (.node .leaf T08.a_27801 .leaf)) T08.a_27900 (.node (.node (.node .leaf T08.a_28000 .leaf) T08.a_28100 .leaf) T08.a_28200 (.node .leaf T08.a_28300 .leaf))))) T08.a_28400 (.node (.node (.node (.node (.node (.node .leaf T08.a_28500 .leaf) T08.a_28600 .leaf) T08.a_28700 (.node .leaf T08.a_28800 .leaf)) T08.a_28900 (.node (.node (.node .leaf T08.a_29000 .leaf) T08.a_29100 .leaf) T08.a_29200 (.node .leaf T08.a_29201 .leaf))) T08.a_29300 (.node (.node (.node (.node .leaf T08.a_29400 .leaf) T08.a_29401 .leaf) T08.a_29500 (.node .leaf T08.a_29600 .leaf)) T08.a_29700 (.node (.node (.node .leaf T08.a_29800 .leaf) T08.a_29900 .leaf) T08.a_30000 (.node .leaf T08.a_30100 .leaf)))) T08.a_30200 (.node (.node (.node (.node (.node .leaf T08.a_30300 .leaf) T08.a_30400 .leaf) T08.a_30500 (.node .leaf T08.a_30600 .leaf)) T08.a_30700 (.node (.node (.node .leaf T08.a_30800 .leaf) T08.a_30900 .leaf) T08.a_31000 (.node .leaf T08.a_31001 .leaf))) T08.a_31002 (.node (.node (.node (.node .leaf T08.a_31100 .leaf) T08.a_31200 .leaf) T08.a_31300 (.node .leaf T08.a_31400 .leaf)) T08.a_31500 (.node (.node (.node .leaf T08.a_31501 .leaf) T08.a_31502 .leaf) T08.a_31503 (.node .leaf T08.a_31504 .leaf)))))) T08.a_31505 (.node (.node (.node (.node (.node (.node (.node .leaf T08.a_31506 .leaf) T08.a_31600 .leaf) T08.a_31700 (.node (.node .leaf T08.a_31800 .leaf) T08.a_31900 .leaf)) T08.a_32000 (.node (.node (.node .leaf T08.a_32100 .leaf) T08.a_32101 .leaf) T08.a_32102 (.node .leaf T08.a_32200 .leaf))) T08.a_32300 (.node (.node (.node (.node .leaf T08.a_32400 .leaf) T08.a_32500 .leaf) T08.a_32600 (.node .leaf T08.a_32700 .leaf)) T08.a_32800 (.node (.node (.node .leaf T08.a_32900 .leaf) T08.a_33000 .leaf) T08.a_33100 (.node .leaf T08.a_33200 .leaf)))) T08.a_33300 (.node (.node (.node (.node (.node .leaf T08.a_33400 .leaf) T09.a_33500 .leaf) T09.a_33501 (.node .leaf T09.a_33600 .leaf)) T09.a_33700 (.node (.node (.node .leaf T09.a_33800 .leaf) T09.a_33900 .leaf) T09.a_34000 (.node .leaf T09.a_34100 .leaf))) T09.a_34200 (.node (.node (.node (.node .leaf T09.a_34201 .leaf) T09.a_34300 .leaf) T09.a_34400 (.node .leaf T09.a_34500 .leaf)) T09.a_34600 (.node (.node (.node .leaf T09.a_34700 .leaf) T09.a_34800 .leaf) T09.a_34900 (.node .leaf T09.a_35000 .leaf))))) T09.a_35100 (.node (.node (.node (.node (.node (.node .leaf T09.a_35200 .leaf) T09.a_35300 .leaf) T09.a_35400 (.node .leaf T09.a_35500 .leaf)) T09.a_35600 (.node (.node (.node .leaf T09.a_35700 .leaf) T09.a_35800 .leaf) T09.a_35900 (.node .leaf T09.a_35901 .leaf))) T09.a_36000 (.node (.node (.node (.node .leaf T09.a_36100 .leaf) T09.a_36200 .leaf) T09.a_36300 (.node .leaf T09.a_36400 .leaf)) T09.a_36500 (.node (.node (.node .leaf T09.a_36600 .leaf) T09.a_36700 .leaf) T09.a_36800 (.node .leaf T09.a_36900 .leaf)))) T09.a_37000 (.node (.node (.node (.node (.node .leaf T09.a_37100 .leaf) T09.a_37200 .leaf) T09.a_37300 (.node .leaf T09.a_37400 .leaf)) T09.a_37500 (.node (.node (.node .leaf T09.a_37600 .leaf) T09.a_37700 .leaf) T09.a_37800 (.node .leaf T09.a_37900 .leaf))) T09.a_38000 (.node (.node (.node (.node .leaf T09.a_38100 .leaf) T09.a_38200 .leaf) T09.a_38300 (.node .leaf T09.a_38400 .leaf)) T09.a_38500 (.node (.node (.node .leaf T09.a_38501 .leaf) T09.a_38502 .leaf) T09.a_38503 (.node .leaf T09.a_38504 .leaf))))))) T09.a_38505 (.node (.node (.node (.node (.node (.node (.node (.node .leaf T09.a_38506 .leaf) T09.a_38507 .leaf) T09.a_38508 (.node (.node .leaf T09.a_38600 .leaf) T09.a_38700 .leaf)) T09.a_38800 (.node (.node (.node .leaf T09.a_38900 .leaf) T09.a_39000 .leaf) T09.a_39100 (.node .leaf T09.a_39200 .leaf))) T09.a_39300 (.node (.node (.node (.node .leaf T09.a_39301 .leaf) T09.a_39400 .leaf) T09.a_39500 (.node .leaf T09.a_39600 .leaf)) T09.a_39700 (.node (.node (.node .leaf T09.a_39800 .leaf) T09.a_39900 .leaf) T09.a_40000 (.node .leaf T09.a_40100 .leaf)))) T09.a_40200 (.node (.node (.node (.node (.node .leaf T09.a_40201 .leaf) T09.a_40300 .leaf) T09.a_40400 (.node .leaf T09.a_40500 .leaf)) T09.a_40600 (.node (.node (.node .leaf T09.a_40700 .leaf) T09.a_40800 .leaf) T09.a_40900 (.node .leaf T09.a_41000 .leaf))) T09.a_41100 (.node (.node (.node (.node .leaf T09.a_41200 .leaf) T09.a_41300 .leaf) T09.a_41400 (.node .leaf T09.a_41401 .leaf)) T09.a_41402 (.node (.node (.node .leaf T09.a_41403 .leaf) T09.a_41404 .leaf) T09.a_41405 (.node .leaf T09.a_41406 .leaf))))) T09.a_41407 (.node (.node (.node (.node (.node (.node .leaf T09.a_41408 .leaf) T09.a_41409 .leaf) T09.a_41410 (.node .leaf T09.a_41411 .leaf)) T09.a_41412 (.node (.node (.node .leaf T09.a_41413 .leaf) T09.a_41414 .leaf) T09.a_41415 (.node .leaf T09.a_41416 .leaf))) T09.a_41417 (.node (.node (.node (.node .leaf T09.a_41418 .leaf) T09.a_41500 .leaf) T09.a_41600 (.node .leaf T09.a_41601 .leaf)) T09.a_41602 (.node (.node (.node .leaf T09.a_41603 .leaf) T09.a_41604 .leaf) T09.a_41605 (.node .leaf T09.a_41606 .leaf)))) T09.a_41700 (.node (.node (.node (.node (.node .leaf T09.a_41800 .leaf) T09.a_41900 .leaf) T09.a_42000 (.node .leaf T09.a_42100 .leaf)) T09.a_42200 (.node (.node (.node .leaf T09.a_42300 .leaf) T09.a_42400 .leaf) T09.a_42500 (.node .leaf T09.a_42600 .leaf))) T09.a_42700 (.node (.node (.node (.node .leaf T09.a_42800 .leaf) T09.a_42900 .leaf) T09.a_43000 (.node .leaf T09.a_43100 .leaf)) T09.a_43200 (.node (.node (.node .leaf T09.a_43300 .leaf) T09.a_43400 .leaf) T09.a_43500 (.node .leaf T09.a_43600 .leaf)))))) T09.a_43700 (.node (.node (.node (.node (.node (.node (.node .leaf T09.a_43800 .leaf) T09.a_43900 .leaf) T09.a_44000 (.node .leaf T09.a_44100 .leaf)) T09.a_44200 (.node (.node (.node .leaf T09.a_44300 .leaf) T09.a_44400 .leaf) T09.a_44401 (.node .leaf T09.a_44500 .leaf))) T09.a_44600 (.node (.node (.node (.node .leaf T09.a_44700 .leaf) T09.a_44800 .leaf) T09.a_44801 (.node .leaf T09.a_44802 .leaf)) T09.a_44803 (.node (.node (.node .leaf T09.a_44900 .leaf) T09.a_45000 .leaf) T09.a_45100 (.node .leaf T09.a_45101 .leaf)))) T09.a_45200 (.node (.node (.node (.node (.node .leaf T10.a_45300 .leaf) T10.a_45400 .leaf) T10.a_45500 (.node .leaf T10.a_45600 .leaf)) T10.a_45700 (.node (.node (.node .leaf T10.a_45800 .leaf) T10.a_45900 .leaf) T10.a_46000 (.node .leaf T10.a_46100 .leaf))) T10.a_46200 (.node (.node (.node (.node .leaf T10.a_46300 .leaf) T10.a_46400 .leaf) T10.a_46500 (.node .leaf T10.a_46600 .leaf)) T10.a_46700 (.node (.node (.node .leaf T10.a_46800 .leaf) T10.a_46900 .leaf) T10.a_47000 (.node .leaf T10.a_47100 .leaf))))) T10.a_47200 (.node (.node (.node (.node (.node (.node .leaf T10.a_47300 .leaf) T10.a_47400 .leaf) T10.a_47500 (.node .leaf T10.a_47600 .leaf)) T10.a_47700 (.node (.node (.node .leaf T10.a_47800 .leaf) T10.a_47900 .leaf) T10.a_48000 (.node .leaf T10.a_48100 .leaf))) T10.a_48200 (.node (.node (.node (.node .leaf T10.a_48300 .leaf) T10.a_48400 .leaf) T10.a_48500 (.node .leaf T10.a_48600 .leaf)) T10.a_48700 (.node (.node (.node .leaf T10.a_48701 .leaf) T10.a_48800 .leaf) T10.a_48900 (.node .leaf T10.a_48901 .leaf)))) T10.a_48902 (.node (.node (.node (.node (.node .leaf T10.a_49000 .leaf) T10.a_49100 .leaf) T10.a_49200 (.node .leaf T10.a_49300 .leaf)) T10.a_49400 (.node (.node (.node .leaf T10.a_49500 .leaf) T10.a_49501 .leaf) T10.a_49502 (.node .leaf T11.a_49600 .leaf))) T11.a_49700 (.node (.node (.node (.node .leaf T11.a_49800 .leaf) T11.a_49900 .leaf) T11.a_50000 (.node .leaf T12.a_50001 .leaf)) T12.a_50002 (.node (.node (.node .leaf T12.a_50003 .leaf) T13.a_50100 .leaf) T13.a_50200 (.node .leaf T13.a_50300 .leaf)))))))))

/-- All 645 articles concatenated across all 13 Titles. -/
def allArticles : List ArtRec := [T01.articles, T02.articles, T03.articles, T04.articles, T05.articles, T06.articles, T07.articles, T08.articles, T09.articles, T10.articles, T11.articles, T12.articles, T13.articles].flatten

/-- The legal index includes the corrected Art. 168(9^3) designation. -/
def legalParagraphs : List (Desig × ParaRec) := [T01.paragraphs, T02.paragraphs, T03.paragraphs, T04.paragraphs, T05.paragraphs, T06.paragraphs, T07.paragraphs, T08.paragraphs, T09.paragraphs, T10.paragraphs, T11.paragraphs, T12.paragraphs, T13.paragraphs].flatten
/-- Distinct displayed keys for DOM round-trip. Both duplicate nodes are exported separately. -/
def allParagraphs := legalParagraphs.filter (fun p => p.2.domId != 100002106)

/-- Per-Title slices of valid internal cross-references. -/
def allInternalRefsByTitle : List (Nat × List RefOcc) := [
  (1, T01.internalRefs),
  (2, T02.internalRefs),
  (3, T03.internalRefs),
  (4, T04.internalRefs),
  (5, T05.internalRefs),
  (6, T06.internalRefs),
  (7, T07.internalRefs),
  (8, T08.internalRefs),
  (9, T09.internalRefs),
  (10, T10.internalRefs),
  (11, T11.internalRefs),
  (12, T12.internalRefs),
  (13, T13.internalRefs)
]

/-- All valid internal cross-references across all 13 Titles. -/
def allInternalRefs : List RefOcc := [T01.internalRefs, T02.internalRefs, T03.internalRefs, T04.internalRefs, T05.internalRefs, T06.internalRefs, T07.internalRefs, T08.internalRefs, T09.internalRefs, T10.internalRefs, T11.internalRefs, T12.internalRefs, T13.internalRefs].flatten

/-- Exclusions: 1=rangeOrSelf, 2=externalFlagged, 3=externalUnnumbered, 4=externalActCollision, 5=repealedTargetLitera, 6=missingTargetPoint. -/
def allParserExcludedRefs : List (Nat × Desig × Desig × Desig × Desig × Nat) := [T01.parserExcludedRefs, T02.parserExcludedRefs, T03.parserExcludedRefs, T04.parserExcludedRefs, T05.parserExcludedRefs, T06.parserExcludedRefs, T07.parserExcludedRefs, T08.parserExcludedRefs, T09.parserExcludedRefs, T10.parserExcludedRefs, T11.parserExcludedRefs, T12.parserExcludedRefs, T13.parserExcludedRefs].flatten

/-- Saving/deeming clause register for the full 13-Title census (extends CF.reviewedSavingClauses with F08 self-meta). -/
def censusSavingClauses : List SavingClause := [
  -- ID 1: Art. 45 alin. (23) redirecting Art. 40^2 -> Art. 18^3(2),(9) to Art. 46^2(2),(7) from FY 2025.
  { id := 1
    authorityArt := mkDesig 45, authorityRef := mkDesig 23
    scopeSrcArt := mkDesig 40 2, fromTargetArt := mkDesig 18 3
    app := .fiscalYearsStartingFrom 2025
    knownFrom := ymd 2024 12 5
    requiresPriorScope := false
    action := .redirect (mkDesig 46 2) [(mkDesig 2, mkDesig 2), (mkDesig 9, mkDesig 7)] },
  -- ID 2: OG 3/2025 Art. IV conditional historical preservation for modified FY started in 2024.
  { id := 2
    authorityArt := 0, authorityRef := 1000505340
    scopeSrcArt := mkDesig 40 2, fromTargetArt := mkDesig 18 3
    app := .modifiedFiscalYearStartedIn 2024
    knownFrom := ymd 2025 1 31
    requiresPriorScope := true
    action := .preserveHistorical (ymd 2024 12 31) },
  -- ID 3: Art. 45 alin. (23) meta-deeming self-reference (F08) naming Art. 18^3(2),(9) to redirect Art. 40^2.
  { id := 3
    authorityArt := mkDesig 45, authorityRef := mkDesig 23
    scopeSrcArt := mkDesig 45, fromTargetArt := mkDesig 18 3
    app := .fiscalYearsStartingFrom 2025
    knownFrom := ymd 2024 12 5
    requiresPriorScope := false
    action := .redirect (mkDesig 46 2) [(mkDesig 2, mkDesig 2), (mkDesig 9, mkDesig 7)] }
]

def unreviewedTransitionalRepeals13 : List Desig := [mkDesig 18 3]

/-- Curated 8-paragraph Art. 18^1 sunset reference set from l1_triaged_refs.json (S01..S08). -/
def sunset18_1_triagedRefs : List RefOcc := [
  -- S01: Art. 20^1(4) -> Art. 18^1(11^1) [sunset_2027_candidate_live]
  { id := 201, src := { art := 2001, para := 400 }, dst := { art := 1801, para := 1101 }, anchor := .live, srcApp := .always },
  -- S02: Art. 25(4) -> Art. 18^1() [sunset_2027_candidate_live]
  { id := 202, src := { art := 2500, para := 400 }, dst := { art := 1801, para := 0 }, anchor := .live, srcApp := .always },
  -- S03: Art. 40^2(4) -> Art. 18^1(3,12) [sunset_2027_candidate_live]
  { id := 203, src := { art := 4002, para := 400 }, dst := { art := 1801, para := 300 }, anchor := .live, srcApp := .always },
  -- S04: Art. 40^2(7^1) -> Art. 18^1(3,12) [sunset_2027_candidate_live]
  { id := 204, src := { art := 4002, para := 701 }, dst := { art := 1801, para := 300 }, anchor := .live, srcApp := .always },
  -- S05: Art. 45(20) -> Art. 18^1(11^1) [sunset_2027_exhausted_cohort]
  { id := 205, src := { art := 4500, para := 2000 }, dst := { art := 1801, para := 1101 }, anchor := .live, srcApp := .cohortIncomeYear 2024 },
  -- S06: Art. 45(21) -> Art. 18^1() [sunset_2027_anchored_ok]
  { id := 206, src := { art := 4500, para := 2100 }, dst := { art := 1801, para := 0 }, anchor := .asInForceUntil (ymd 2027 1 1), srcApp := .always },
  -- S07: Art. 45(21^1) -> Art. 18^1(3) [sunset_2027_anchored_ok]
  { id := 207, src := { art := 4500, para := 2101 }, dst := { art := 1801, para := 300 }, anchor := .asInForceUntil (ymd 2027 1 1), srcApp := .always },
  -- S08: Art. 45(21^2) -> Art. 18^1(3,12) [sunset_2027_anchored_ok]
  { id := 208, src := { art := 4500, para := 2102 }, dst := { art := 1801, para := 300 }, anchor := .asInForceUntil (ymd 2027 1 1), srcApp := .always }
]

/-- All 4 Art. 40^2(4),(7^1) -> Art. 18^3(2),(9) references redirected to Art. 46^2(2),(7) by Art. 45(23). -/
def sunset40_2_redirectRefs : List RefOcc := [
  { id := 211, src := { art := mkDesig 40 2, para := mkDesig 4 }, dst := { art := mkDesig 18 3, para := mkDesig 2 }, anchor := .live },
  { id := 212, src := { art := mkDesig 40 2, para := mkDesig 4 }, dst := { art := mkDesig 18 3, para := mkDesig 9 }, anchor := .live },
  { id := 213, src := { art := mkDesig 40 2, para := mkDesig 7 1 }, dst := { art := mkDesig 18 3, para := mkDesig 2 }, anchor := .live },
  { id := 214, src := { art := mkDesig 40 2, para := mkDesig 7 1 }, dst := { art := mkDesig 18 3, para := mkDesig 9 }, anchor := .live }
]

/-- Category of certified Portalul Legislativ consolidation defect. -/
inductive PortalDefectKind where
  | mislabelledParagraph (reconstructedPara : Desig)
  | duplicateActiveSibling (suppressedDuplicate : Bool)
deriving DecidableEq, Repr

/-- Certified provenance record for a Portalul Legislativ DOM consolidation defect. -/
structure PortalDefectRec where
  art : Desig
  displayedPara : Desig
  canonicalDomId : Nat
  defectiveDomId : Nat
  embeddedNoteDomId : Nat
  byteStart : Nat
  byteEnd : Nat
  textSha : Nat
  spanSha : Nat
  bothRepealed : Bool
  kind : PortalDefectKind
deriving DecidableEq, Repr

/-- Certified Portalul Legislativ defects from data/processed/portal_defects.json and provenance/manifest.jsonl. -/
def portalDefects : List PortalDefectRec := [
  -- PORTAL_DEFECT_ART_168_PARA_9_3: Art. 168(9^3) mislabelled as (9^2) at id_litA100002106.
  { art := mkDesig 168
    displayedPara := mkDesig 9 2
    canonicalDomId := 100002105
    defectiveDomId := 100002106
    embeddedNoteDomId := 13864717
    byteStart := 3297819
    byteEnd := 3298629
    textSha := 23233897054438782923467709436354827918122585280201258000011219158357351545445
    spanSha := 87870655375022590148284862795980662992521064716588337233928146820318100570533
    bothRepealed := true
    kind := .mislabelledParagraph (mkDesig 9 3) },
  -- PORTAL_DEFECT_ART_342_PARA_1_3: Art. 342(1^3) contiguous active sibling duplicate at id_litA38066496.
  { art := mkDesig 342
    displayedPara := mkDesig 1 3
    canonicalDomId := 11447093
    defectiveDomId := 38066496
    embeddedNoteDomId := 26143850
    byteStart := 5590918
    byteEnd := 5592033
    textSha := 101428849974023175657707389127292633773051196790594542113736423392781253451228
    spanSha := 82086813634702445325748984181398985774810794520410729935976417570322797616360
    bothRepealed := false
    kind := .duplicateActiveSibling true }
]

/-- The 2 Portal-defect DOM paragraph nodes (3,015 distinct + 2 defect nodes = 3,017 manifest DOM nodes). -/
def portalDefectDomParas : List (Desig × ParaRec) := [
  (mkDesig 168, ⟨mkDesig 9 2, true, some (ymd 2018 1 1), 23233897054438782923467709436354827918122585280201258000011219158357351545445, 100002106, false, none, none⟩),
  (mkDesig 342, ⟨mkDesig 1 3, false, none, 101428849974023175657707389127292633773051196790594542113736423392781253451228, 38066496, false, none, none⟩)
]

/-- Reviewed effective texts and historical observations by article, paragraph and date. -/
def versionPins : List (Desig × Desig × Day × Nat) := [
  (7600, 300, ymd 2026 12 10, 89513347673638828870246035378231444945839120544983476808290203491275261412368),
  (9600, 100, ymd 2026 12 10, 67439087350553238706800283313218922311893840395157534633933816026745591927862),
  (14500, 100, ymd 2026 12 10, 56994691548576976753340043664051936449739125271424066860411540553384481742751),
  (25500, 1200, ymd 2026 12 10, 3522044704865674539790639910689230745315852308376829102485512628387841025687),
  (34500, 305, ymd 2026 12 10, 61812116700385534763575267165939960618423547095245165594989258505507303215171),
  (39700, 100, ymd 2026 12 10, 44308705161980570895482412408200224854597105469943275066893282942285543646726),
  (46500, 600, ymd 2026 12 10, 60766941099304268410483256971645769010764247497452599576309552680503131464591),
  (34300, 600, ymd 2027 4 1, 105446618809398857521166799967174012112298183844145299134137184061331983086641),
  (34300, 0, ymd 2027 4 1, 69765568221667285722338932408845572157548029063776823940841102711390115464636),
  (800, 500, ymd 2027 1 1, 22706038646834611770886167088112218394169246723263389470140938063367686285118),
  (6800, 403, ymd 2027 1 1, 86554589061310245394852965086847916826768864697673486156204171708349541745181),
  (7600, 300, ymd 2027 1 1, 88136881686277932765570304812419874069107835381217357638542285361099809407108),
  (7600, 401, ymd 2027 1 1, 114367566482619575761639673030148770773171085614918422458774643834031289639614),
  (7600, 1301, ymd 2027 1 1, 46947755134796091225838896387624592733347827126372060823372442498696235046578),
  (7600, 1400, ymd 2027 1 1, 65506397239108502119458297899393066675469371595052531825344936425932033005405),
  (7800, 200, ymd 2027 1 1, 51034567696051534677141985736871962597016230594695420384687769058801289737021),
  (9300, 100, ymd 2027 1 1, 101128010835952725424588415737701592498644815314683619164292592492548888172735),
  (9300, 200, ymd 2027 1 1, 102575629492723168942683095138183822584914370610842857750239626444776318639806),
  (13000, 302, ymd 2027 1 1, 34882145239419240624525900077732020803020332369372700493095757252802764718990),
  (15500, 100, ymd 2027 1 1, 6776007940817448171800601460447210740335456176391402426597525073057999194941),
  (22300, 200, ymd 2027 1 1, 42714684562514737142488683459456804093192490781094504556196642674133816781599),
  (34300, 1200, ymd 2031 1 1, 95710881997475621179700268105700669813284279469200970806238668375555984993414),
  (800, 0, ymd 2027 1 1, 2155626788535972678300754477690558756386741977518081454964165222108601308626),
  (6800, 0, ymd 2027 1 1, 60981638854992613064360525090809789882297706194262481291574392614623556333908),
  (7600, 0, ymd 2027 1 1, 86372863276298089122467597183233352430849237915937276158957286616801246423268),
  (7800, 0, ymd 2027 1 1, 33567041723549997289917032767150842588266175057608392418599463759271287788187),
  (9300, 0, ymd 2027 1 1, 85919929383271754142604952550206509283061637416579842845182372305731261781155),
  (13000, 0, ymd 2027 1 1, 72976967551944890703391045916279971842812464875703561790880711462030758747929),
  (15500, 0, ymd 2027 1 1, 72871869032372899110183817368311984082784116617332864045912009475632109726909),
  (22300, 0, ymd 2027 1 1, 21999546064820235202965130217757364472237140985230276395167878957776150301478),
  (34300, 0, ymd 2031 1 1, 99751908144547096645209516539227719476691448855171836534090297191615108590292),
  (6000, 0, ymd 2027 1 1, 13893468475479366006413856217167596178743288519894676270037235302147042831973),
  (9100, 0, ymd 2027 1 1, 69114207681940956072953411417788196270550812531297513941652314323515502933058),
  (9200, 0, ymd 2027 1 1, 109423198761812997051194614056784571266072651814737212333825598345673596469303),
  (9602, 0, ymd 2027 1 1, 105985144819166395351215428944244276749427817497216935552929186279662314219421),
  (14200, 0, ymd 2027 1 1, 14127026141837661070045035934970351592816628706472474862984513411566859263505),
  (33100, 600, ymd 2026 12 11, 36625733239961392263677982166446541657027687863745789415869792587911981889235),
  (45600, 101, ymd 2026 12 11, 56068994858820247043614533872747738452668683493209683340435144392234742554877),
  (45600, 301, ymd 2026 12 11, 63131586948200107170647572815788086063240471195769696615476742934997634616966),
  (45700, 101, ymd 2026 12 11, 75991992788791357365600888633010734274030882201358162460690488493082739153287),
  (45800, 200, ymd 2026 12 11, 75991992788791357365600888633010734274030882201358162460690488493082739153287),
  (46000, 1000, ymd 2026 12 11, 106600837496734000906029063588586869639120620545297388760978945664150214914217),
  (46100, 400, ymd 2026 12 11, 72373332674800952652816147345281575801500718496287204260420441410465248091229),
  (46400, 101, ymd 2026 12 11, 54435797247585414625328889445636445059257911925754573952006367579226996940689),
  (46400, 200, ymd 2026 12 11, 34869221992541355121709985622849292487853200231843971268343826305792533166627),
  (46900, 101, ymd 2026 12 11, 88827114319434305158409675759612810853990735115845719962085973583421725772505),
  (48901, 100, ymd 2026 12 11, 65024065530610056521973122686688534557943056746798711433480610656631934297172),
  (48902, 101, ymd 2026 12 11, 27464497882991294128361215140078203041729110842663955372427411946027982158449),
  (49100, 101, ymd 2026 12 11, 61325474458702911497325722167817368794076133796441342131942700800304777025695),
  (49100, 401, ymd 2026 12 11, 83674492510347815122549905239127994905583873078147771257346526006780070206506),
  (33100, 0, ymd 2026 12 11, 40364212917670726746946627029900105156960755512459220627428543778566342204101),
  (45600, 0, ymd 2026 12 11, 81074000548118965653309760434100257372596656886920160770123684215164002902418),
  (45700, 0, ymd 2026 12 11, 43736706547607572450908064517661070343308401628013200438533064380183498360299),
  (45800, 0, ymd 2026 12 11, 72620079792172144413424168323786767468457735309667434853155677869733317775289),
  (46000, 0, ymd 2026 12 11, 69114655117349072762303225630658755857373251167283140829939487743096270336918),
  (46100, 0, ymd 2026 12 11, 20945238623433678373927713593724674415946427869367334059002474953688616368162),
  (46400, 0, ymd 2026 12 11, 48943554472864473355380262603018489146773749786219764007319973272870049416004),
  (46900, 0, ymd 2026 12 11, 69057870440224298950663859323060962074395795898671532848486614192118541357127),
  (48901, 0, ymd 2026 12 11, 40925176071224445890534319132118033639425585257291347569472721194677975393858),
  (48902, 0, ymd 2026 12 11, 35794907195041940922026626563849196434631455486810299179008187850455586993191),
  (49100, 0, ymd 2026 12 11, 837332904844974550737412630283340368216459538918455369546196728604479304878),
  (4601, 100, ymd 2026 12 19, 101690564813727656906126438513578263520776039285054009322045048981738912078058),
  (4602, 1000, ymd 2026 12 19, 43296547879471614945805779483878450584446719132233247795980460154799927395819),
  (45600, 101, ymd 2026 12 19, 95339549477051284901220070250036737915121597452791411673299231597715815357013),
  (46400, 101, ymd 2026 12 19, 101966388707499794201213091941274653340541750622394029461368547861233078779306),
  (46900, 101, ymd 2026 12 19, 1281585458664516767479956648569751175219703216569823380004176623080952711436),
  (43500, 1101, ymd 2027 1 18, 106171926002954970050164240490454808333693488808082127366978718847300970521168),
  (43500, 1102, ymd 2027 1 18, 109211642703337768004969142378327802728999042930778541822905987102456957294218),
  (44900, 200, ymd 2027 1 18, 101425454671555378349986487776763906172685930780516054947387903882415044056719),
  (44900, 300, ymd 2027 1 18, 45224420723801630668814680144154734884926478140935517315433773834133679065701),
  (10000, 100, ymd 2028 1 1, 33922247549210905394659657881987965371793477806470963133289158989974631460243),
  (15400, 100, ymd 2028 1 1, 114003632074174977406985354814297630810427736997904819470542370423802441467724),
  (15706, 0, ymd 2028 1 1, 36798764700660476135312089279467270909557087593962259804504898668129136689239),
  (22008, 400, ymd 2028 1 1, 23233897054438782923467709436354827918122585280201258000011219158357351545445),
  (34200, 112, ymd 2027 1 1, 35825250762430482837256300369639590995667919751806713631013078791757739981980),
  (34200, 0, ymd 2027 1 1, 57426677109321066931833758500495480402717280125716734630363312818626818131020),
  (4601, 0, ymd 2026 12 19, 15940580661409677900189081882574002281306307850749934957837097639028363148730),
  (4602, 0, ymd 2026 12 19, 91930692041803421230159629615933596658160438377361939940899282477808750491081),
  (45600, 0, ymd 2026 12 19, 101862350575221916188370598333047729772819190354415961965370937849999965757080),
  (46400, 0, ymd 2026 12 19, 61794781987610331016834859834179868076472194957923273682136778815613181949878),
  (46900, 0, ymd 2026 12 19, 25686360904243189919941094235159600406628419632123614689017242356660658140294),
  (43500, 0, ymd 2027 1 18, 66279852047916250175796045110640932497793874838629492015202952700635047159154),
  (44900, 0, ymd 2027 1 18, 33566604641783647129279703039623893472899141517145925442594086423543184241736),
  (10000, 0, ymd 2028 1 1, 54765732240536549214597314860420753792203993382473655405777123907919436807607),
  (15400, 0, ymd 2028 1 1, 105497179534289974298909183348645742375274822595168939053580324278256119353325),
  (22008, 0, ymd 2028 1 1, 38316091272520216389972802444936834803012694167935757415863035900373785799260),
  (46000, 100, ymd 2028 1 1, 23233897054438782923467709436354827918122585280201258000011219158357351545445),
  (46000, 400, ymd 2028 1 1, 23233897054438782923467709436354827918122585280201258000011219158357351545445),
  (46000, 0, ymd 2028 1 1, 68247808045229332654371561588786665127913609520141195397723674352198354326120),
  (4700, 0, ymd 2025 1 1, 30544358333969767957592297769336390796052476723231871223557169949392179269434),
  (4700, 100, ymd 2025 1 1, 85893291768690630830877574344820345111276543674856310831734991502113846006290),
  (4700, 101, ymd 2025 1 1, 68446878356209327266366629254806883980713561907790947595137937184757813343674),
  (4700, 200, ymd 2025 1 1, 8437414549300133473988308342671840190572655425001308966708544109991193804813),
  (4700, 300, ymd 2025 1 1, 28392284548346874128702369801425727072135447725949644004945361000870431299428),
  (4700, 400, ymd 2025 1 1, 95765085506477130842259329235412765341260694017318650529993983678045390067274),
  (4700, 500, ymd 2025 1 1, 24815390590970204953888025286732706749413798407958886130069253005990138837124),
  (4700, 600, ymd 2025 1 1, 110964942230570139198512711552338258659935511488088261765708812437488653526146),
  (4700, 0, ymd 2026 3 1, 70246532417624174085578709040888222019543640759143471801354836023385552982427),
  (4700, 100, ymd 2026 3 1, 95690607569242679206570228517962827784107111856559942900900604388686582308403),
  (4700, 101, ymd 2026 3 1, 14733307254981481427658935875975887614562902184804564937872332031574057369554),
  (4700, 200, ymd 2026 3 1, 8437414549300133473988308342671840190572655425001308966708544109991193804813),
  (4700, 300, ymd 2026 3 1, 28392284548346874128702369801425727072135447725949644004945361000870431299428),
  (4700, 400, ymd 2026 3 1, 95765085506477130842259329235412765341260694017318650529993983678045390067274),
  (4700, 500, ymd 2026 3 1, 24815390590970204953888025286732706749413798407958886130069253005990138837124),
  (4700, 600, ymd 2026 3 1, 110964942230570139198512711552338258659935511488088261765708812437488653526146),
  (5100, 0, ymd 2025 1 1, 101032577584200227445016580902112719240358666816518633692066453728197878327986),
  (5100, 100, ymd 2025 1 1, 73643008190003507629305395594474033699041104578788710279188274359953043650882),
  (5100, 101, ymd 2025 1 1, 67124471721033551927461056647473563205606827152456417599891087052401685198988),
  (5100, 200, ymd 2025 1 1, 8437414549300133473988308342671840190572655425001308966708544109991193804813),
  (5100, 300, ymd 2025 1 1, 41622563766740808426001937755250734130918974729919405436953737954949018391902),
  (5100, 400, ymd 2025 1 1, 98237933918445115194800319953952508598434400313888770036935956470901081916694),
  (5100, 401, ymd 2025 1 1, 39306603549265882714049142036665280860730230333960410871351291032364311066686),
  (5100, 402, ymd 2025 1 1, 19403017487685359957408830181803110924645935982837997980872184041465367369608),
  (5100, 403, ymd 2025 1 1, 46700544145318348556718297556001193360200065328661564373894377169218320842051),
  (5100, 500, ymd 2025 1 1, 24815390590970204953888025286732706749413798407958886130069253005990138837124),
  (5100, 600, ymd 2025 1 1, 110964942230570139198512711552338258659935511488088261765708812437488653526146),
  (5100, 0, ymd 2026 1 1, 21015357894287613111666701832918137761629764234007478279046908995769995121415),
  (5100, 100, ymd 2026 1 1, 63395335879118108027831210851748537454619191654774197975624525854120586233002),
  (5100, 101, ymd 2026 1 1, 101861721715275401379692210565361652984711822272627014016761354019086068079178),
  (5100, 200, ymd 2026 1 1, 8437414549300133473988308342671840190572655425001308966708544109991193804813),
  (5100, 300, ymd 2026 1 1, 41622563766740808426001937755250734130918974729919405436953737954949018391902),
  (5100, 400, ymd 2026 1 1, 98237933918445115194800319953952508598434400313888770036935956470901081916694),
  (5100, 401, ymd 2026 1 1, 23670201337005009556411403610876860521552200325219060134767995412915032425336),
  (5100, 402, ymd 2026 1 1, 49649800817265449993083134476719814450673889361805512610093818997429141903441),
  (5100, 403, ymd 2026 1 1, 29191508854076829529720124643838318100752856635767548649201868956237722881615),
  (5100, 500, ymd 2026 1 1, 24815390590970204953888025286732706749413798407958886130069253005990138837124),
  (5100, 600, ymd 2026 1 1, 110964942230570139198512711552338258659935511488088261765708812437488653526146),
  (9700, 0, ymd 2025 1 1, 25117663510789245369982357572454357800681728174930956234280864250639113295358),
  (9700, 100, ymd 2025 1 1, 87596303244292671460847626958572931992102501922755125041411015883143888385074),
  (9700, 200, ymd 2025 1 1, 55060107221189402936191029190286440448245456417472986907473629162335977337355),
  (9700, 300, ymd 2025 1 1, 97686783076799776564927682816788963357920271403020488516678347604958181028246),
  (9700, 400, ymd 2025 1 1, 13537571415765571339082270068123632386304358575101147379932672325580283651782),
  (9700, 500, ymd 2025 1 1, 37594019031844334819133131962130692760677830752248744876674101755158042430545),
  (9700, 600, ymd 2025 1 1, 64807393478161192686603962053909600884690737806669362542577719196173384301132),
  (9700, 700, ymd 2025 1 1, 88700490939551184784329340299457447191467717129393275391357477529563323896355),
  (9700, 800, ymd 2025 1 1, 88318454393113567203721905321578939039379950132965798398818962415296808502220),
  (9700, 801, ymd 2025 1 1, 110129994048553979737106697765754193360180186020296147587851472895913551334393),
  (9700, 802, ymd 2025 1 1, 63827860295038842807818045616758448163317570505053201391626997092559971484466),
  (9700, 803, ymd 2025 1 1, 87306196903336969156786040732619828672824552508793741295891874246981345630452),
  (9700, 804, ymd 2025 1 1, 73155782501948179748334272300282035084560217482292046162456437035715616632719),
  (9700, 805, ymd 2025 1 1, 46207253054821764394835888716027838624935226305084424344984719509013745993247),
  (9700, 900, ymd 2025 1 1, 36204891482267274774716676291574186872341456755927625430616851061431623272824),
  (9700, 0, ymd 2025 8 1, 72861692450339323492852687957708733649642329965892018890465075118423296100316),
  (9700, 100, ymd 2025 8 1, 87596303244292671460847626958572931992102501922755125041411015883143888385074),
  (9700, 200, ymd 2025 8 1, 55060107221189402936191029190286440448245456417472986907473629162335977337355),
  (9700, 300, ymd 2025 8 1, 97686783076799776564927682816788963357920271403020488516678347604958181028246),
  (9700, 400, ymd 2025 8 1, 13537571415765571339082270068123632386304358575101147379932672325580283651782),
  (9700, 500, ymd 2025 8 1, 37594019031844334819133131962130692760677830752248744876674101755158042430545),
  (9700, 600, ymd 2025 8 1, 64807393478161192686603962053909600884690737806669362542577719196173384301132),
  (9700, 700, ymd 2025 8 1, 97831592916990144704060889126127907573568233603671747338039181974531024487385),
  (9700, 800, ymd 2025 8 1, 88318454393113567203721905321578939039379950132965798398818962415296808502220),
  (9700, 801, ymd 2025 8 1, 110129994048553979737106697765754193360180186020296147587851472895913551334393),
  (9700, 802, ymd 2025 8 1, 63827860295038842807818045616758448163317570505053201391626997092559971484466),
  (9700, 803, ymd 2025 8 1, 87306196903336969156786040732619828672824552508793741295891874246981345630452),
  (9700, 804, ymd 2025 8 1, 73155782501948179748334272300282035084560217482292046162456437035715616632719),
  (9700, 805, ymd 2025 8 1, 46207253054821764394835888716027838624935226305084424344984719509013745993247),
  (9700, 900, ymd 2025 8 1, 36204891482267274774716676291574186872341456755927625430616851061431623272824),
  (9700, 0, ymd 2026 1 1, 60426341224426609449147929336808097804340946068795970743854879323321349031305),
  (9700, 100, ymd 2026 1 1, 87596303244292671460847626958572931992102501922755125041411015883143888385074),
  (9700, 200, ymd 2026 1 1, 55060107221189402936191029190286440448245456417472986907473629162335977337355),
  (9700, 300, ymd 2026 1 1, 97686783076799776564927682816788963357920271403020488516678347604958181028246),
  (9700, 400, ymd 2026 1 1, 13537571415765571339082270068123632386304358575101147379932672325580283651782),
  (9700, 500, ymd 2026 1 1, 37594019031844334819133131962130692760677830752248744876674101755158042430545),
  (9700, 600, ymd 2026 1 1, 64807393478161192686603962053909600884690737806669362542577719196173384301132),
  (9700, 700, ymd 2026 1 1, 97831592916990144704060889126127907573568233603671747338039181974531024487385),
  (9700, 800, ymd 2026 1 1, 88318454393113567203721905321578939039379950132965798398818962415296808502220),
  (9700, 801, ymd 2026 1 1, 88542667625052245325031651452550016677535288004899623395031760728482020353172),
  (9700, 802, ymd 2026 1 1, 63827860295038842807818045616758448163317570505053201391626997092559971484466),
  (9700, 803, ymd 2026 1 1, 87306196903336969156786040732619828672824552508793741295891874246981345630452),
  (9700, 804, ymd 2026 1 1, 73155782501948179748334272300282035084560217482292046162456437035715616632719),
  (9700, 805, ymd 2026 1 1, 46207253054821764394835888716027838624935226305084424344984719509013745993247),
  (9700, 900, ymd 2026 1 1, 36204891482267274774716676291574186872341456755927625430616851061431623272824),
  (17000, 0, ymd 2025 1 1, 55900319997103953965862083102175685430836514078553964955735493324899402676541),
  (17000, 100, ymd 2025 1 1, 43220875367437443440934341279753952586874227083702470663515414203154010291618),
  (17000, 200, ymd 2025 1 1, 755971591980031835156172391249320172611553892734449225487381570054499353088),
  (17000, 300, ymd 2025 1 1, 54091961517503708016691612032183940370099639010030024629154340583747278004394),
  (17000, 400, ymd 2025 1 1, 40115745325471645745966131341180450047264035591351834779539294682242046899581),
  (17000, 500, ymd 2025 1 1, 92041537620851262937305645699186349668424151267079037165001815151604873782744),
  (17000, 0, ymd 2026 1 1, 43983583040304997344912502728668001791643021029747034800172897414296555227186),
  (17000, 100, ymd 2026 1 1, 95872582934356218959834015778366584847504142998248454966349220639716090403981),
  (17000, 200, ymd 2026 1 1, 755971591980031835156172391249320172611553892734449225487381570054499353088),
  (17000, 300, ymd 2026 1 1, 54091961517503708016691612032183940370099639010030024629154340583747278004394),
  (17000, 400, ymd 2026 1 1, 19407165001448595375793001633532542241936913648563147249257180179821395371025),
  (17000, 500, ymd 2026 1 1, 92041537620851262937305645699186349668424151267079037165001815151604873782744),
  (29100, 0, ymd 2025 1 1, 114280003764450983812871862703974617125363801554435470087869327575365130099318),
  (29100, 100, ymd 2025 1 1, 25022667022001129965478634775198222201720890813756883286538400985818146283974),
  (29100, 200, ymd 2025 1 1, 52411458890299262971537945182628241448739956838790564908427392690250797541091),
  (29100, 300, ymd 2025 1 1, 20114361840292695568530951068978643689883576844530213558752060607635085660521),
  (29100, 301, ymd 2025 1 1, 56232883565789367792932868177306069666856873320778824945006077523892453296345),
  (29100, 302, ymd 2025 1 1, 64619668732846397111561146640315817505409497923466543863423588310947638020557),
  (29100, 303, ymd 2025 1 1, 27808778256039038386617699161535469833283731059180592944789353966236031864214),
  (29100, 304, ymd 2025 1 1, 79680910357473492925443466844449546273986028973338608270854014421984309483741),
  (29100, 305, ymd 2025 1 1, 17712934119619324583787604214794878349018807015504817430311048067373001351126),
  (29100, 306, ymd 2025 1 1, 111196118852735829376877281236799374244585909741302238906647090407788133910553),
  (29100, 307, ymd 2025 1 1, 26653387635878376363362398969254374789704241567572774563535276429269944002560),
  (29100, 308, ymd 2025 1 1, 49844549402376557321608667539937147770173002676375164512593585649924772952136),
  (29100, 400, ymd 2025 1 1, 93686992097053388002285839046965596500151644768963432960091851745771576737381),
  (29100, 500, ymd 2025 1 1, 70549333295713324763702519739515925064227516407496353493851498058747291357492),
  (29100, 600, ymd 2025 1 1, 99336721141735162158671391815013857049520679748670245992207255974124875605057),
  (29100, 700, ymd 2025 1 1, 41944132594090410282249440094378628441712404737372468215762262771222120603963),
  (29100, 800, ymd 2025 1 1, 51563060445825573011876681407304051657147580784132448487399390148922008197626),
  (29100, 0, ymd 2025 8 1, 68171415831908174571064309127897055420499336087101541650965542944020652897504),
  (29100, 100, ymd 2025 8 1, 88644662140527567765899296371926533627299444226527559064161899560412012044375),
  (29100, 200, ymd 2025 8 1, 53922957272466105221284427986918161650991283203447681078541506719890944999425),
  (29100, 300, ymd 2025 8 1, 41622563766740808426001937755250734130918974729919405436953737954949018391902),
  (29100, 301, ymd 2025 8 1, 56232883565789367792932868177306069666856873320778824945006077523892453296345),
  (29100, 302, ymd 2025 8 1, 70225738305661824284039774023986357033872439404844001470554219816813892697415),
  (29100, 303, ymd 2025 8 1, 3457413171359507515320985422225374759870757380010661255652841863874101699601),
  (29100, 304, ymd 2025 8 1, 67835885479019076403721313585953224007889619883894267236221971904819547091575),
  (29100, 305, ymd 2025 8 1, 17712934119619324583787604214794878349018807015504817430311048067373001351126),
  (29100, 306, ymd 2025 8 1, 91530000178092151886020157464554472971674166436625019105743012269848626174045),
  (29100, 307, ymd 2025 8 1, 112483803705903969134742275254954728132498782376122176553879387349774842920894),
  (29100, 308, ymd 2025 8 1, 49844549402376557321608667539937147770173002676375164512593585649924772952136),
  (29100, 400, ymd 2025 8 1, 93686992097053388002285839046965596500151644768963432960091851745771576737381),
  (29100, 500, ymd 2025 8 1, 70549333295713324763702519739515925064227516407496353493851498058747291357492),
  (29100, 600, ymd 2025 8 1, 99336721141735162158671391815013857049520679748670245992207255974124875605057),
  (29100, 700, ymd 2025 8 1, 41944132594090410282249440094378628441712404737372468215762262771222120603963),
  (29100, 800, ymd 2025 8 1, 51563060445825573011876681407304051657147580784132448487399390148922008197626)
]

def versionDigest (art para : Desig) (day : Day) : Option Nat :=
  (versionPins.find? (fun p => p.1 == art && p.2.1 == para && p.2.2.1 == day)).map (·.2.2.2)

end RoFiscal.Generated.CF.All
