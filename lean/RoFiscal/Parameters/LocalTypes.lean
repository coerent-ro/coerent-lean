-- ABOUTME: Shared local-tax data types used by both municipal rate tables and Title IX rules.
-- ABOUTME: Keeps RoFiscal.Articles.TitleIX_X fully qualified names without pulling L2 articles into Parameters.

import Init.Data.Rat

namespace RoFiscal.Articles.TitleIX_X

/-- Local council rate evidence (exact rational ratios, e.g. `10 / 10000` for `0.10%`).
    `prior2025Rate` holds the rate of the floor year: 2025 for a 2026 assessment, 2026 for a later one
    (`buildingRateFloorYear`). For PF (`Arts. 457(1^1)` & `458(2)`) it is MANDATORY (`D01` fix): the rate
    cannot be lower than the rate of the floor year. -/
structure CouncilRate where
  currentRate   : Option Rat
  prior2025Rate : Option Rat := none
deriving DecidableEq, Repr

/-- Locality administrative rank (`0, I-V`, `Art. 457(6)` and `Art. 465`). -/
inductive LocalityRank where
  | rank0 | rankI | rankII | rankIII | rankIV | rankV
deriving DecidableEq, Repr

end RoFiscal.Articles.TitleIX_X
