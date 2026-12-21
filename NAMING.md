# Naming rules / Reguli de denumire

## English

These rules cover Lean modules and declarations, and the public identifiers derived from them. Run `python -m scripts.naming_lint` from the repository root to list the names that break the rules it checks. The top of the script names those rules. Add `--strict` to fail on any finding. A justified exception is one line `rule<TAB>finding` in `scripts/naming_exceptions.tsv`, with the finding written exactly as the report prints it.

A name says what the thing is in the law. It does not say how it was built, who wrote it, or when.

### Modules

| Rule | Example |
| --- | --- |
| A module path is `RoFiscal/<Area>/<Subject>.lean`. | `RoFiscal/Articles/Art084.lean` |
| An article module is `Art<NNN>`, `Art<NNN>s<K>` for a superscript article, or `Art<NNN>_<NNN>` for a range. An article number belongs to one file. | `Art046s1.lean`, `Art094_097.lean` |
| No numbered layer (`L1`, `L2`, `L3`), no `_Gold`, no model or process word (`Opus`, `Astra`, `Neon`, `Batch`). | |
| No year, unless it is part of an act number. | `Oug8_2026` is allowed. `Compliance2026` is not. |

### Declarations

| Rule | Example |
| --- | --- |
| A function that returns a `Verdict` starts with `eval`. Do not use `resolve`, `check`, `compute`, `apply`, `classify`, `assess`, `determine` or `ask` for it. | `evalArt84OrdinaryRentalAnnual` |
| The article reference comes right after the verb. Write `Art<N>`, and `Art<N>s<K>` for a superscript article. | `evalArt22s1Innovation`, not `evalArt22_sup1_Innovation` or `basketVat291` |
| A composed calculation has no article reference. | `evalPayslip` |
| A predicate starts with `is`, `has` or `can` and returns `Bool`. | `isMicroEnterprise` |
| A public function takes one `Facts` record. Its fields use full words. | `(facts : PayslipFacts)`, not `(s : …) (d : …)` |
| The input record is `<Calculation>Facts`. The output record is `<Calculation>Result`. | `PayslipFacts`, `PayslipResult` |
| A category enum ends in `Kind`. A state enum ends in `Status`. | `IncomeKind`, `FilingStatus` |
| `…Bani` is a whole number of bani. `…ExactBani` is an amount in bani that can include a fraction of a ban, typed `Rat`. | `taxBani`, `taxExactBani` |
| Dates use `Core` types only. No private date structure, leap-year test or day conversion. | |
| No year in a name, unless it is part of an act number. Dated values come from the parameter tables. | `minimumWageBani`, not `mw2025GrossLei` |
| No model, review or process word, and no `Gold` as a quality marker. | not `reg_audit_astra_lane_e_blocker1_…` |
| A theorem is `<subject>_<property>`. | `payslip_net_le_gross` |
| Identifiers are English. A Romanian legal term has one English identifier, used the same way in every name. `data/glossary.tsv` gives that form for each term, with the provision it comes from. The lint check `glossary-term` lists every name that uses a rejected form. | `minimumWageJan1Bani`, not `mwJan1Bani` |

### Public identifiers

The catalog derives these from the Lean names. Do not write them by hand.

| Identifier | Rule | Example |
| --- | --- | --- |
| Calculation ID | snake_case of the Lean function name without `eval` | `art84_ordinary_rental_annual`, `payslip` |
| Field key | snake_case of the field path, with the unit as suffix: `_lei`, `_pct`, `_date`, `_year`. No calculation prefix. | `contractual_rent_lei` |
| Enum value | snake_case of the constructor | `lei_contractual` |

## Română

Regulile acoperă modulele și declarațiile Lean, precum și identificatorii publici derivați din ele. Rulează `python -m scripts.naming_lint` din rădăcina proiectului pentru a lista numele care încalcă regulile pe care le verifică scriptul. Începutul scriptului numește aceste reguli. Cu `--strict`, comanda eșuează la orice abatere. O excepție justificată este o linie `regulă<TAB>abatere` în `scripts/naming_exceptions.tsv`, cu abaterea scrisă exact cum o afișează raportul.

Un nume spune ce reprezintă elementul în lege. Nu spune cum a fost construit, cine l-a scris sau când.

### Module

| Regulă | Exemplu |
| --- | --- |
| Calea unui modul este `RoFiscal/<Zonă>/<Subiect>.lean`. | `RoFiscal/Articles/Art084.lean` |
| Un modul de articol se numește `Art<NNN>`, `Art<NNN>s<K>` pentru un articol cu indice sau `Art<NNN>_<NNN>` pentru un interval. Un număr de articol aparține unui singur fișier. | `Art046s1.lean`, `Art094_097.lean` |
| Fără straturi numerotate (`L1`, `L2`, `L3`), fără `_Gold`, fără nume de model sau de proces (`Opus`, `Astra`, `Neon`, `Batch`). | |
| Fără an, cu excepția anului din numărul unui act. | `Oug8_2026` este permis. `Compliance2026` nu este. |

### Declarații

| Regulă | Exemplu |
| --- | --- |
| O funcție care întoarce un `Verdict` începe cu `eval`. Nu folosi `resolve`, `check`, `compute`, `apply`, `classify`, `assess`, `determine` sau `ask` pentru ea. | `evalArt84OrdinaryRentalAnnual` |
| Trimiterea la articol urmează imediat după verb. Scrie `Art<N>`, iar pentru un articol cu indice `Art<N>s<K>`. | `evalArt22s1Innovation`, nu `evalArt22_sup1_Innovation` sau `basketVat291` |
| Un calcul compus nu are trimitere la articol. | `evalPayslip` |
| Un predicat începe cu `is`, `has` sau `can` și întoarce `Bool`. | `isMicroEnterprise` |
| O funcție publică primește o singură înregistrare `Facts`. Câmpurile ei folosesc cuvinte întregi. | `(facts : PayslipFacts)`, nu `(s : …) (d : …)` |
| Înregistrarea de intrare este `<Calcul>Facts`. Cea de ieșire este `<Calcul>Result`. | `PayslipFacts`, `PayslipResult` |
| O enumerare de categorii se termină în `Kind`. O enumerare de stări se termină în `Status`. | `IncomeKind`, `FilingStatus` |
| `…Bani` este un număr întreg de bani. `…ExactBani` este o sumă în bani care poate include o fracțiune de ban, de tip `Rat`. | `taxBani`, `taxExactBani` |
| Datele calendaristice folosesc doar tipurile din `Core`. Fără structuri proprii de dată, teste de an bisect sau conversii de zile. | |
| Fără an în nume, cu excepția anului din numărul unui act. Valorile datate vin din tabelele de parametri. | `minimumWageBani`, nu `mw2025GrossLei` |
| Fără nume de model, de revizie sau de proces și fără `Gold` ca marcaj de calitate. | nu `reg_audit_astra_lane_e_blocker1_…` |
| O teoremă se numește `<subiect>_<proprietate>`. | `payslip_net_le_gross` |
| Identificatorii sunt în engleză. Un termen juridic românesc are un singur identificator englezesc, folosit la fel în fiecare nume. `data/glossary.tsv` dă această formă pentru fiecare termen, cu prevederea din care provine. Verificarea `glossary-term` a scriptului listează fiecare nume care folosește o formă respinsă. | `minimumWageJan1Bani`, nu `mwJan1Bani` |

### Identificatori publici

Catalogul îi derivă din numele Lean. Nu îi scrie de mână.

| Identificator | Regulă | Exemplu |
| --- | --- | --- |
| ID de calcul | snake_case al numelui funcției Lean, fără `eval` | `art84_ordinary_rental_annual`, `payslip` |
| Cheie de câmp | snake_case al căii câmpului, cu unitatea ca sufix: `_lei`, `_pct`, `_date`, `_year`. Fără prefixul calculului. | `contractual_rent_lei` |
| Valoare de enumerare | snake_case al constructorului | `lei_contractual` |
