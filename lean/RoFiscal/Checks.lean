-- ABOUTME: Legislative CI registry pinning all active L1/L2/ANAF Fiscal Code citations (plus repealed Art. 27 sentinel) to live normalize_v1 SHA-256 digests.
-- ABOUTME: Any OUG amending any cited statutory paragraph turns `citations_fresh` or `citations_fresh_full_estate` red across BOTH `CF.corpus` and `corpus13`.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF
import RoFiscal.Corpus.CF.All
import RoFiscal.Resolve.Resolve
import RoFiscal.Findings.StructuralFindings
import RoFiscal.Articles.TitleII_III
import RoFiscal.CrossCheck.D212_SpecA
import RoFiscal.Calculations.AnnualReturn
import RoFiscal.Articles.TitleVI
import RoFiscal.Articles.TitleVII
import RoFiscal.Articles.TitleVIII
import RoFiscal.Articles.TitleIX_X
import RoFiscal.Calculations.Payslip
import RoFiscal.Articles.CapitalGains
import RoFiscal.Articles.ProfitDeep
import RoFiscal.Articles.TitleIIs1_Xs1
import RoFiscal.Articles.TitleIX_Rem
import RoFiscal.Articles.VatSpecial
import RoFiscal.Articles.CitIntlPillar2
import RoFiscal.Articles.TitleIX_Exemptions
import RoFiscal.Articles.VatResidual
import RoFiscal.Procedure.ProcSanctions
import RoFiscal.Articles.CitResidual
import RoFiscal.Articles.PitSscResidual
import RoFiscal.Resolve.FcResidualPins

namespace RoFiscal.Checks

open RoFiscal.Corpus
open RoFiscal.Generated.CF
open RoFiscal.Generated.CF.All
open RoFiscal.Resolve

/-- All 25 core PoC pinned statutory citations across L1 (Art. 18^1(16)-(17), Art. 45(23))
    and L2 (Titles III, IV, V) for the 2026-12-10 legislatie.just.ro snapshot. -/
def allRuleCitations : List Cite := [
  -- L1 IMCA Sunset & Redirection Clause (Art. 18^1(16),(17), Art. 45(23))
  { art := 1801, para := 1600, textSha := 41365970139827843234006172452339471441224205627025967443057240276580722999131 },
  { art := 1801, para := 1700, textSha := 109590567883417663042450654651226383507154827244572345651077326569348643307522 },
  { art := 4500, para := 2300, textSha := 50873370998448051299181106761321289361237519208962980176213687062384645670288 },
  -- Title III Microenterprise (Art. 47(1),(1^1), Art. 51(1), Art. 52(1),(5))
  { art := 4700, para := 100, textSha := 60357772801064821086191101968368849978440968771832990967753775462322989508925 },
  { art := 4700, para := 101, textSha := 26336632946709427037229394261036685326758977537524170240067657166336855552015 },
  { art := 5100, para := 100, textSha := 23059532160769988109580407790690555569767953580690221911294570793010195377702 },
  { art := 5200, para := 100, textSha := 40481784429332501621012691741124067696612050947336486980042779038949200570569 },
  { art := 5200, para := 500, textSha := 87016179393173934047715548280306264241948144571124874488035445425108476088399 },
  -- Title IV Income Tax, Rounding & Dividends (Art. 66, Art. 68(5), Art. 97(7))
  { art := 6600, para := 0,   textSha := 106643969688151491146589299324731070042785856464233432206222092085915931404968 },
  { art := 6800, para := 500, textSha := 58302028450335721191264430584398183794064526354563262807159676537406529313187 },
  { art := 9700, para := 700, textSha := 25987439460888703486925986375761464076709432104745446373771302181706653425230 },
  -- Title V Social Contributions CAS & CASS (Art. 135^1(3), 138, 148(1),(2), 151(1), 156, 170(1)-(4), 174(2),(6),(7), 174^1(1))
  { art := 13501, para := 300, textSha := 106669816297763631852607166351160961105640465279831370463922766071469392756450 },
  { art := 13800, para := 0,   textSha := 89128266395301883191756729894295095953712528935498417181413357120159438126923 },
  { art := 14800, para := 100, textSha := 26634965858148143518755301445992752953210839208820719422026042591206658653077 },
  { art := 14800, para := 200, textSha := 63662289331688867439460990452609221188152120167532040225040356155618234086894 },
  { art := 15100, para := 100, textSha := 61867639696366304432730637623959927603556942191767968883086323314956040105560 },
  { art := 15600, para := 0,   textSha := 84953994603189840171649997083143298328846329051800189822266270574397128480714 },
  { art := 17000, para := 100, textSha := 102999127864463708549477029025383622328065701213351445526553456543424495448575 },
  { art := 17000, para := 200, textSha := 100518274577238411463625800034485558662039541967056978068030836999737301882683 },
  { art := 17000, para := 300, textSha := 56216418128320843815177443173225213525114236984635397767285240190219844477953 },
  { art := 17000, para := 400, textSha := 52047370190936862593844571459568464428116096072787631443522727270714010255010 },
  { art := 17400, para := 200, textSha := 66639085854875960153008538170282575250845121427354205876225027498948093523162 },
  { art := 17400, para := 600, textSha := 27840832804092323803743765551584067743443177503996606876498540508268664416112 },
  { art := 17400, para := 700, textSha := 90176206030444221107360661235976712166587909009011788329483277379732733838885 },
  { art := 17401, para := 100, textSha := 89362269815477223069875912648420531154863658554495631065917558602870740142303 }
]

/-- Additional 23 statutory Fiscal Code citations referenced across `TitleII_III`,
    `AnnualReturn`, and `Oracles/ANAF` (Art. 11(1) artificial transactions, Art. 45(21) IMCA/Art. 46^2
    exemption, Art. 69(1)-(3) income norms, Art. 84(1)-(3) & 84^1(1)-(6) rental tax, Art. 151(3),(4),(6),(9)
    CAS proration/non-refundability, Art. 154(1) CASS exemptions, Art. 174(9) & 174^1(10) optional CASS
    credit, Art. 180(2) optional CASS base, and Art. 182 voluntary social contributions). -/
def additionalStatutoryCitations : List Cite := [
  { art := 1100, para := 100, textSha := 77019705097870072358985103990165097343477721025292368278216359844346066404597 },
  { art := 4500, para := 2100, textSha := 82099869764619697632596139252866615030907448614637991151422873669592766485477 },
  { art := 6900, para := 100, textSha := 60218188743707909494936550326407452560195931098099534106921239305497572377084 },
  { art := 6900, para := 200, textSha := 45513923592341596428304102829454389129728977465201990800880046725160297855687 },
  { art := 6900, para := 300, textSha := 100107277328945760034188983270829718316313722687769617774122505440264380096769 },
  { art := 8400, para := 100, textSha := 63578364534965872497847986846086976920907850142201271894816518361987273776959 },
  { art := 8400, para := 200, textSha := 33462014695822374200954540550732821095551537588232087965566555889239513826114 },
  { art := 8400, para := 300, textSha := 14402098708194104483096364448421778819841309038593700555811596794201876695241 },
  { art := 8401, para := 100, textSha := 84628395427563113805565192823356290865597472542285991291981568420527243400537 },
  { art := 8401, para := 200, textSha := 45041859309529817958989363277413857014412479941035759659608472199981690509185 },
  { art := 8401, para := 300, textSha := 106986955292817881612004183890457592952280250464179401237395361680555866274230 },
  { art := 8401, para := 400, textSha := 81182981432037965722683385631023728673168735282582232529119690788899765928537 },
  { art := 8401, para := 500, textSha := 14253773004259272154374466444139242522097854506438150756050906756914571676384 },
  { art := 8401, para := 600, textSha := 18645443115649110511924101524555956539906553012531470533596742827393643016012 },
  { art := 15100, para := 300, textSha := 28957528417738443713408955130124135730854858269925102301558598753413125596209 },
  { art := 15100, para := 400, textSha := 44860140735426650520358889972687063207014830616344874413592872100475728939954 },
  { art := 15100, para := 600, textSha := 14059735704220087987027637256353588994970234176099381487599995527723323984491 },
  { art := 15100, para := 900, textSha := 111632501821121828285977148956748142188689876127351671712364765783431453204958 },
  { art := 15400, para := 100, textSha := 502900781283757259234005835594562649425290413546115808636974846823612209812 },
  { art := 17400, para := 900, textSha := 38801148751742326541455040204167935824270793111547539095734327649125840251371 },
  { art := 17401, para := 1000, textSha := 23336548519517958050508996235603481440222858089918749215734457721006613433052 },
  { art := 18000, para := 200, textSha := 74471509414445750703685741862483161062322478972259217613859450815609747865024 },
  { art := 18200, para := 0, textSha := 19640336251480502792481336979633998771727848926584337209303931537131335265969 }
]

/-- Active D212 statutory citations (excluding the intentional Art. 27 repealed sentinel). -/
def activeD212Citations : List Cite :=
  RoFiscal.CrossCheck.D212_SpecA.d212_cites.filter (fun c => c.art != 2700)

private def mergeDedupKeysAux : Nat → List (Desig × Desig) → List (Desig × Desig) → List (Desig × Desig)
  | _, [], ys => ys
  | _, xs, [] => xs
  | 0, xs, _ => xs
  | fuel + 1, x :: xs, y :: ys =>
      if RoFiscal.Registry.FcResidualPins.citeKeyLt x y then
        x :: mergeDedupKeysAux fuel xs (y :: ys)
      else if RoFiscal.Registry.FcResidualPins.citeKeyLt y x then
        y :: mergeDedupKeysAux fuel (x :: xs) ys
      else
        x :: mergeDedupKeysAux fuel xs ys

private def mergeKeyPairs : List (List (Desig × Desig)) → List (List (Desig × Desig))
  | [] => []
  | [a] => [a]
  | a :: b :: rest => mergeDedupKeysAux (a.length + b.length) a b :: mergeKeyPairs rest

private def mergeAllKeysAux : Nat → List (List (Desig × Desig)) → List (Desig × Desig)
  | _, [] => []
  | _, [a] => a
  | 0, a :: _ => a
  | fuel + 1, xss => mergeAllKeysAux fuel (mergeKeyPairs xss)

/-- O(N log N) structurally recursive deduplication of `(art, para)` citation keys (kernel-fast). -/
def dedupCiteKeys (cites : List Cite) : List (Desig × Desig) :=
  mergeAllKeysAux 16 (cites.map fun c => [(c.art, c.para)])

/-- Deduplicated active Fiscal Code citation keys across all L1/L2/ANAF registries. -/
def distinctActiveCiteKeys : List (Desig × Desig) :=
  dedupCiteKeys (
    allRuleCitations ++
    RoFiscal.Articles.TitleII_III.titleII_III_all_cites ++
    activeD212Citations ++
    additionalStatutoryCitations
  )

/-- Legislative CI theorem (Core 25): EVERY one of the 25 core L1/L2 citations is live and byte-identical
    (after normalize_v1) to BOTH `CF.corpus` and the 13-title `corpus13` from live legislatie.just.ro! -/
theorem citations_fresh :
    allRuleCitations.all (citeFresh corpus) = true ∧
    allRuleCitations.all (citeFresh corpus13) = true := by
  decide +kernel

/-- Legislative CI theorem (Full Estate — 167 pin entries across Core 25 + Title II-III Gold 73 +
    D212 46 + Additional 23 = 139 distinct active Fiscal Code statutory nodes):
    EVERY active L1/L2/ANAF statutory node pinned across the full estate is live and byte-identical
    to BOTH `CF.corpus` AND `corpus13`, AND the Art. 27 sentinel is confirmed repealed! -/
theorem citations_fresh_full_estate :
    allRuleCitations.length = 25 ∧
    RoFiscal.Articles.TitleII_III.titleII_III_all_cites.length = 73 ∧
    activeD212Citations.length = 46 ∧
    additionalStatutoryCitations.length = 23 ∧
    distinctActiveCiteKeys.length = 139 ∧
    RoFiscal.Articles.TitleII_III.titleII_III_all_cites.all (citeFresh corpus) = true ∧
    RoFiscal.Articles.TitleII_III.titleII_III_all_cites.all (citeFresh corpus13) = true ∧
    activeD212Citations.all (citeFresh corpus) = true ∧
    activeD212Citations.all (citeFresh corpus13) = true ∧
    additionalStatutoryCitations.all (citeFresh corpus) = true ∧
    additionalStatutoryCitations.all (citeFresh corpus13) = true ∧
    (match corpus.find 2700 with | some a => a.repealed | none => false) = true ∧
    (match corpus13.find 2700 with | some a => a.repealed | none => false) = true := by
  decide +kernel

/-- Legislative CI theorem (Title II-III Gold 73 — core 59 + supplemental 14):
    EVERY one of the 73 statutory nodes pinned in `TitleII_III` is live and byte-identical to `corpus`! -/
theorem titleII_III_gold_all_73_cites_fresh :
    RoFiscal.Articles.TitleII_III.titleII_III_all_cites.all (citeFresh corpus) = true := by
  decide +kernel

/-- Deduplicated active Fiscal Code citation keys across ALL 13 titles (Titles I–XI). -/
def distinctActiveCiteKeysAll13 : List (Desig × Desig) :=
  dedupCiteKeys (
    allRuleCitations ++
    RoFiscal.Articles.TitleII_III.titleII_III_all_cites ++
    activeD212Citations ++
    additionalStatutoryCitations ++
    RoFiscal.Articles.TitleVI.titleVI_gold_cites ++
    RoFiscal.Articles.TitleVII.titleVII_vat_cites ++
    RoFiscal.Articles.TitleVIII.titleVIII_gold_cites ++
    RoFiscal.Articles.TitleIX_X.titleIX_X_tax_cites
  )

/-- Legislative CI theorem (ALL 13 Titles — 698 pin entries = 670 distinct active Fiscal Code nodes):
    EVERY active statutory node pinned across Titles I–XI (Core 25 + Title II–III 73 + D212 46 +
    Additional 23 + Title VI 88 + Title VII 98 + Title VIII 221 + Title IX–X 124) is live and
    byte-identical (after normalize_v1) to `corpus13` from legislatie.just.ro! -/
theorem citations_fresh_all_13_titles :
    RoFiscal.Articles.TitleVI.titleVI_gold_cites.length = 88 ∧
    RoFiscal.Articles.TitleVII.titleVII_vat_cites.length = 98 ∧
    RoFiscal.Articles.TitleVIII.titleVIII_gold_cites.length = 221 ∧
    RoFiscal.Articles.TitleIX_X.titleIX_X_tax_cites.length = 124 ∧
    distinctActiveCiteKeysAll13.length = 670 ∧
    RoFiscal.Articles.TitleVI.titleVI_gold_cites.all (citeFresh corpus13) = true ∧
    RoFiscal.Articles.TitleVII.titleVII_vat_cites.all (citeFresh corpus13) = true ∧
    RoFiscal.Articles.TitleVIII.titleVIII_gold_cites.all (citeFresh corpus13) = true ∧
    RoFiscal.Articles.TitleIX_X.titleIX_X_tax_cites.all (citeFresh corpus13) = true := by
  decide +kernel

/-- All 6 active Titlul XI (Final Provisions: Arts. 501–503) statutory nodes in `T13.tree`,
    completing 13-of-13 title citation coverage across the entire Fiscal Code. -/
def titleXI_final_cites : List Cite := [
  { art := 50100, para := 0,   textSha := 44298178426095302736746174204614222627551284369955757116519758383796910333260 },
  { art := 50200, para := 100, textSha := 42552697892265552603431058129402766948901997895632942183809360172889852675049 },
  { art := 50200, para := 101, textSha := 3958953973866005215774638132539249248894628998730150760440488625629841187121 },
  { art := 50200, para := 200, textSha := 100820216152723384409233073751604832784494834503348505183530737756490681866677 },
  { art := 50200, para := 300, textSha := 83079712386353790883364263338527137406515413892313859714631780451465245438314 },
  { art := 50300, para := 0,   textSha := 95791550502973711542871851719567970487749236769148478327980508042075687252557 }
]

/-- Deduplicated active Fiscal Code citation keys across ALL 13 of 13 titles PLUS all 5 Tier 1 Gold lanes
    (`Payslip` 177 + `CapitalGains` 157 + `ProfitDeep` 130 + `TitleIIs1_Xs1` 51 +
    `TitleIX_Rem` 55 + `Title XI` 6 = 576 new pin entries; 1,274 total entries -> 1,223 distinct active nodes). -/
def distinctActiveCiteKeysTier1Full : List (Desig × Desig) :=
  dedupCiteKeys (
    allRuleCitations ++
    RoFiscal.Articles.TitleII_III.titleII_III_all_cites ++
    activeD212Citations ++
    additionalStatutoryCitations ++
    RoFiscal.Articles.TitleVI.titleVI_gold_cites ++
    RoFiscal.Articles.TitleVII.titleVII_vat_cites ++
    RoFiscal.Articles.TitleVIII.titleVIII_gold_cites ++
    RoFiscal.Articles.TitleIX_X.titleIX_X_tax_cites ++
    RoFiscal.Calculations.Payslip.payroll_cites ++
    RoFiscal.Articles.CapitalGains.capGains_cites ++
    RoFiscal.Articles.CapitalGains.capGains_titleV_cites ++
    RoFiscal.Articles.ProfitDeep.profitDeep_cites ++
    RoFiscal.Articles.TitleIIs1_Xs1.titleIIs1_Xs1_gold_cites ++
    RoFiscal.Articles.TitleIIs1_Xs1.titleIIs1_gold_supporting_cites ++
    RoFiscal.Articles.TitleIX_Rem.titleIX_rem_gold_cites ++
    titleXI_final_cites
  )

/-- Legislative CI theorem (Tier 1 Full Estate — 1,274 pin entries = 1,223 distinct active Fiscal Code nodes across ALL 13/13 titles):
    EVERY active statutory node pinned across all 5 Tier 1 Gold modules (`Payroll`, `CapGains`, `ProfitDeep`,
    `TitleIIs1_Xs1`, `TitleIX_Rem`) plus Titlul XI (`Arts. 501–503`) is live and byte-identical to `corpus13`! -/
theorem citations_fresh_tier1_full_estate :
    RoFiscal.Calculations.Payslip.payroll_cites.length = 177 ∧
    RoFiscal.Articles.CapitalGains.capGains_cites.length = 150 ∧
    RoFiscal.Articles.CapitalGains.capGains_titleV_cites.length = 7 ∧
    RoFiscal.Articles.ProfitDeep.profitDeep_cites.length = 130 ∧
    RoFiscal.Articles.TitleIIs1_Xs1.titleIIs1_Xs1_gold_cites.length = 50 ∧
    RoFiscal.Articles.TitleIIs1_Xs1.titleIIs1_gold_supporting_cites.length = 1 ∧
    RoFiscal.Articles.TitleIX_Rem.titleIX_rem_gold_cites.length = 55 ∧
    titleXI_final_cites.length = 6 ∧
    distinctActiveCiteKeysTier1Full.length = 1223 ∧
    RoFiscal.Calculations.Payslip.payroll_cites.all (citeFresh corpus13) = true ∧
    RoFiscal.Articles.CapitalGains.capGains_cites.all (citeFresh corpus13) = true ∧
    RoFiscal.Articles.CapitalGains.capGains_titleV_cites.all (citeFresh corpus13) = true ∧
    RoFiscal.Articles.ProfitDeep.profitDeep_cites.all (citeFresh corpus13) = true ∧
    RoFiscal.Articles.TitleIIs1_Xs1.titleIIs1_Xs1_gold_cites.all (citeFresh corpus13) = true ∧
    RoFiscal.Articles.TitleIIs1_Xs1.titleIIs1_gold_supporting_cites.all (citeFresh corpus13) = true ∧
    RoFiscal.Articles.TitleIX_Rem.titleIX_rem_gold_cites.all (citeFresh corpus13) = true ∧
    titleXI_final_cites.all (citeFresh corpus13) = true := by
  decide +kernel

/-- Negative control: mutating any single digit of a cited hash causes `citeFresh` to fail on both trees! -/
theorem citations_fresh_catches_mutation :
    citeFresh corpus { art := 9700, para := 700, textSha := 12345 } = false ∧
    citeFresh corpus13 { art := 9700, para := 700, textSha := 12345 } = false := by
  decide +kernel

/-- Deduplicated active Fiscal Code citation keys across the entire merged estate:
    Tier 1 Full Estate (`1,223` distinct keys) + Tier 2 (`VATSpecial` 168, `CitIntlPillar2` 84,
    `TitleIX_Exemptions` 83) + Tier 3 merged (`VatResidual` 386, `ProcSanctions` 62, `CitResidual` 181,
    `PitSscResidual` 270) + `FcResidualPins.fcAllResidualPins` (775 = 623 full-article + 152 remaining-paragraph)
    = `3,009` distinct active `(art, para)` keys (`2,958 / 2,958 = 100.00%` of EVERY active pinnable Fiscal Code
    leaf node across all `548 / 548` active articles & all `13 / 13` titles, plus `51` whole-article pins). -/
def distinctActiveCiteKeysMergedEstate : List (Desig × Desig) :=
  dedupCiteKeys (
    allRuleCitations ++
    RoFiscal.Articles.TitleII_III.titleII_III_all_cites ++
    activeD212Citations ++
    additionalStatutoryCitations ++
    RoFiscal.Articles.TitleVI.titleVI_gold_cites ++
    RoFiscal.Articles.TitleVII.titleVII_vat_cites ++
    RoFiscal.Articles.TitleVIII.titleVIII_gold_cites ++
    RoFiscal.Articles.TitleIX_X.titleIX_X_tax_cites ++
    RoFiscal.Calculations.Payslip.payroll_cites ++
    RoFiscal.Articles.CapitalGains.capGains_cites ++
    RoFiscal.Articles.CapitalGains.capGains_titleV_cites ++
    RoFiscal.Articles.ProfitDeep.profitDeep_cites ++
    RoFiscal.Articles.TitleIIs1_Xs1.titleIIs1_Xs1_gold_cites ++
    RoFiscal.Articles.TitleIIs1_Xs1.titleIIs1_gold_supporting_cites ++
    RoFiscal.Articles.TitleIX_Rem.titleIX_rem_gold_cites ++
    titleXI_final_cites ++
    RoFiscal.Articles.VatSpecial.vatSpecial_gold_cites ++
    RoFiscal.Articles.CitIntlPillar2.citIntlPillar2_gold_cites ++
    RoFiscal.Articles.TitleIX_Exemptions.titleIX_exemptions_gold_cites ++
    RoFiscal.Articles.VatResidual.vatResidual_gold_cites ++
    RoFiscal.Procedure.ProcSanctions.procSanctions_gold_fc_cites ++
    RoFiscal.Articles.CitResidual.citResidual_cites ++
    RoFiscal.Articles.PitSscResidual.pitSscResidual_gold_cites ++
    RoFiscal.Registry.FcResidualPins.fcAllResidualPins
  )

/-- Legislative CI theorem (Merged Estate — 3,283 total pin entries = 3,009 distinct active Fiscal Code keys):
    EVERY active statutory node pinned across Tier 1, Tier 2 (`F, G, I`), Tier 3 (`V, S, L, P`), and
    `FcResidualPins.fcAllResidualPins` (`623 + 152 = 775`) is live and byte-identical to `corpus13`,
    achieving 100.00% (`2,958 / 2,958`) active pinnable leaf node freshness across all 548 active articles! -/
theorem citations_fresh_merged_estate :
    RoFiscal.Articles.VatSpecial.vatSpecial_gold_cites.length = 168 ∧
    RoFiscal.Articles.CitIntlPillar2.citIntlPillar2_gold_cites.length = 84 ∧
    RoFiscal.Articles.TitleIX_Exemptions.titleIX_exemptions_gold_cites.length = 83 ∧
    RoFiscal.Articles.VatResidual.vatResidual_gold_cites.length = 386 ∧
    RoFiscal.Procedure.ProcSanctions.procSanctions_gold_fc_cites.length = 62 ∧
    RoFiscal.Articles.CitResidual.citResidual_cites.length = 181 ∧
    RoFiscal.Articles.PitSscResidual.pitSscResidual_gold_cites.length = 270 ∧
    RoFiscal.Registry.FcResidualPins.fcResidualAdminDefPins.length = 623 ∧
    RoFiscal.Registry.FcResidualPins.fcPartialArticleResidualPins.length = 152 ∧
    RoFiscal.Registry.FcResidualPins.fcAllResidualPins.length = 775 ∧
    distinctActiveCiteKeysMergedEstate.length = 3009 ∧
    RoFiscal.Registry.FcResidualPins.strictlySortedKeys distinctActiveCiteKeysMergedEstate = true ∧
    RoFiscal.Articles.VatSpecial.vatSpecial_gold_cites.all (citeFresh corpus13) = true ∧
    RoFiscal.Articles.CitIntlPillar2.citIntlPillar2_gold_cites.all (citeFresh corpus13) = true ∧
    RoFiscal.Articles.TitleIX_Exemptions.titleIX_exemptions_gold_cites.all (citeFresh corpus13) = true ∧
    RoFiscal.Articles.VatResidual.vatResidual_gold_cites.all (citeFresh corpus13) = true ∧
    RoFiscal.Procedure.ProcSanctions.procSanctions_gold_fc_cites.all (citeFresh corpus13) = true ∧
    RoFiscal.Articles.CitResidual.citResidual_cites.all (citeFresh corpus13) = true ∧
    RoFiscal.Articles.PitSscResidual.pitSscResidual_gold_cites.all (citeFresh corpus13) = true ∧
    RoFiscal.Registry.FcResidualPins.fcAllResidualPins.all (citeFresh corpus13) = true := by
  have hks :
      (let ks := distinctActiveCiteKeysMergedEstate
       ks.length == 3009 && RoFiscal.Registry.FcResidualPins.strictlySortedKeys ks) = true := by
    decide +kernel
  simp only [Bool.and_eq_true, beq_iff_eq] at hks
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, hks.1, hks.2, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, RoFiscal.Registry.FcResidualPins.fcAllResidualPins_fresh.2.2⟩

private def sortedSubsetKeysAux : Nat → List (Desig × Desig) → List (Desig × Desig) → Bool
  | _, [], _ => true
  | _, _ :: _, [] => false
  | 0, _ :: _, _ :: _ => false
  | fuel + 1, x :: xs, y :: ys =>
      if RoFiscal.Registry.FcResidualPins.citeKeyLt x y then false
      else if RoFiscal.Registry.FcResidualPins.citeKeyLt y x then sortedSubsetKeysAux fuel (x :: xs) ys
      else sortedSubsetKeysAux fuel xs ys

/-- Linear-time subset check proving every `(art, para)` key in sorted `xs` appears in sorted `ys`. -/
def sortedSubsetKeys (xs ys : List (Desig × Desig)) : Bool :=
  sortedSubsetKeysAux (xs.length + ys.length) xs ys

/-- All 2,958 active (non-repealed, non-eliminated) pinnable leaf `(art, para)` nodes across all 548 active articles and 13 titles in `corpus13`. -/
def allActiveLeafKeysCorpus13 : List (Desig × Desig) :=
  (allArticles.filter fun a => !a.repealed).flatMap fun a =>
    let activeParas := a.paras.toList.filter fun p => !p.repealed && !p.eliminated
    if activeParas.isEmpty then [(a.desig, 0)]
    else activeParas.map fun p => (a.desig, p.desig)

/-- Kernel proof of 100.00% (`2,958 / 2,958`) active pinnable Fiscal Code leaf node coverage across
    ALL `548 / 548` active articles and ALL `13 / 13` titles in `corpus13`. -/
theorem active_leaf_nodes_100pct_fresh_corpus13 :
    allActiveLeafKeysCorpus13.length = 2958 ∧
    (RoFiscal.Registry.FcResidualPins.distinctSortedArts (allActiveLeafKeysCorpus13.map Prod.fst)).length = 548 ∧
    (RoFiscal.Registry.FcResidualPins.distinctSortedArts ((allArticles.filter fun a => !a.repealed).map (·.titleIdx))).length = 13 ∧
    RoFiscal.Registry.FcResidualPins.strictlySortedKeys allActiveLeafKeysCorpus13 = true ∧
    sortedSubsetKeys allActiveLeafKeysCorpus13 distinctActiveCiteKeysMergedEstate = true := by
  have h :
      (let leaves := allActiveLeafKeysCorpus13
       leaves.length == 2958 &&
       (RoFiscal.Registry.FcResidualPins.distinctSortedArts (leaves.map Prod.fst)).length == 548 &&
       (RoFiscal.Registry.FcResidualPins.distinctSortedArts ((allArticles.filter fun a => !a.repealed).map (·.titleIdx))).length == 13 &&
       RoFiscal.Registry.FcResidualPins.strictlySortedKeys leaves &&
       sortedSubsetKeys leaves distinctActiveCiteKeysMergedEstate) = true := by
    decide +kernel
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

end RoFiscal.Checks
