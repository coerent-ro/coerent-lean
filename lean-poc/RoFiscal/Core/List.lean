-- ABOUTME: List uniqueness predicate shared across fiscal rules.
-- ABOUTME: Provides total structural deduplication checking for DecidableEq element lists.

namespace RoFiscal.Core

/-- Deduplication check for arbitrary `DecidableEq` list (total structural recursion). -/
def listUnique {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listUnique xs

end RoFiscal.Core
