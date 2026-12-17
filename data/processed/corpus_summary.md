# Romanian Fiscal Code (Legea nr. 227/2015) — Processed Corpus Summary

## 1. Corpus Scale & Freshness
- **Official live source**: `legislatie.just.ro/Public/DetaliiDocument/171282` (fetched 2026-12-10, latest amendment date in DOM: **2026-10-25**)
- **Secondary Git corpus**: `github.com/lexifina/romania-law` (`lege/2015/227`, 149 historical versions up to **2026-08-08**)
- **Articles**: **645** total (**548** active, **97** repealed, **142** inserted superscript articles like `18^1`, `25^1`, `54^1`)
- **Paragraphs (Alineate)**: **3017** total (**2832** active, **184** repealed, **1** eliminated)
- **Amendment churn**: **2375** legislative modification notes across **121** distinct effective dates (2016-01-01 to 2026-10-25)
- **Cross-source freshness drift**: `[]` present in live official Portalul Legislativ but missing from Lexifina; **2** articles amended after Lexifina's 2026-08-08 snapshot.

## 2. Title Breakdown

| Title | Name | Active Arts | Repealed Arts | Superscript | Active Paras | Eliminated Paras | Amendment Notes |
|---|---|---:|---:|---:|---:|---:|---:|
| Titlul I | Dispoziții generale | 13 | 0 | 1 | 53 | 0 | 22 |
| Titlul II | Impozitul pe profit | 57 | 4 | 27 | 331 | 1 | 222 |
| Titlul II^1 | Impozit suplimentar | 2 | 0 | 2 | 37 | 0 | 19 |
| Titlul III | Impozitul pe veniturile microîntreprinderilor | 12 | 0 | 1 | 48 | 0 | 96 |
| Titlul IV | Impozitul pe venit | 81 | 12 | 16 | 425 | 0 | 544 |
| Titlul V | Contribuții sociale obligatorii | 57 | 59 | 30 | 200 | 0 | 443 |
| Titlul VI | Impozitul pe veniturile obținute din România de nerezidenți  | 27 | 17 | 0 | 78 | 0 | 71 |
| Titlul VII | Taxa pe valoarea adăugată | 84 | 1 | 15 | 632 | 0 | 266 |
| Titlul VIII | Accize și alte taxe speciale | 158 | 2 | 42 | 727 | 0 | 445 |
| Titlul IX | Impozite și taxe locale | 47 | 1 | 5 | 269 | 0 | 208 |
| Titlul X | Impozitul pe construcții | 4 | 1 | 0 | 21 | 0 | 26 |
| Titlul X^1 | Impozitul special pe bunurile imobile și mobile de valoare m | 3 | 0 | 3 | 7 | 0 | 11 |
| Titlul XI | Dispoziții finale | 3 | 0 | 0 | 4 | 0 | 2 |

## 3. Automated Structural Scan (Level 1 — DVNS-Style Pre-Check)
- Internal cross-references scanned in active provisions: **3494** (3460 resolved OK)
- Candidate references to **repealed articles**: **14**
- Candidate references to **repealed paragraphs**: **12**
- Candidate references to **missing articles**: **0**
- Candidate references to **missing paragraphs**: **8**
- Repeated consecutive words in active text: **0**
- Impossible calendar dates: **0**

## 4. Top 12 Amendment Churn Hotspots

| Article | Title | Heading | Notes | Last Amended |
|---|---|---|---:|---|
| Art. 76 | Titlul IV | Definirea veniturilor din salarii și asimilate salariil | 67 | 2026-03-01 |
| Art. 142 | Titlul V | Venituri din salarii și venituri asimilate salariilor c | 41 | 2026-03-01 |
| Art. 25 | Titlul II | Cheltuieli | 38 | 2026-02-25 |
| Art. 168 | Titlul V | Stabilirea și plata contribuției de asigurări sociale d | 34 | 2025-08-01 |
| Art. 68 | Titlul IV | Reguli generale de stabilire a venitului net anual din  | 32 | 2026-03-01 |
| Art. 146 | Titlul V | Stabilirea și plata contribuțiilor de asigurări sociale | 30 | 2025-01-01 |
| Art. 456 | Titlul IX | Scutiri | 30 | 2026-04-16 |
| Art. 133 | Titlul IV | Dispoziții tranzitorii | 29 | 2025-12-18 |
| Art. 336 | Titlul VIII | Definiții | 29 | 2026-03-31 |
| Art. 153 | Titlul V | Contribuabilii/Plătitorii de venit la sistemul de asigu | 27 | 2025-08-01 |
| Art. 342 | Titlul VIII | Nivelul accizelor | 27 | 2026-10-25 |
| Art. 78 | Titlul IV | Determinarea impozitului pe veniturile din salarii și a | 26 | 2026-03-01 |

## 5. Sample Candidate Structural Faults (to manually audit & prove in Lean 4)

### References to Repealed Articles (14 candidates, showing first 10)
- Art. 40^2 alin. (4) -> Art. 18^3 alin. (2): `...ivit art. 18^1 alin. (3) și (12) , respectiv art. 18^3 alin. (2) și (9) , și care sunt efectuate cu persoane afiliate, definite p...`
- Art. 40^2 alin. (7^1) -> Art. 18^3 alin. (2): `...ite potrivit art. 18^1 alin. (3) și (12) sau art. 18^3 alin. (2) și (9) , respectiv cu persoane neafiliate/persoane afiliate care...`
- Art. 40^2 alin. (7^1) -> Art. 18^3 alin. (2): `...ite potrivit art. 18^1 alin. (3) și (12) sau art. 18^3 alin. (2) și (9) , astfel: a) se determină ponderea costului excedentar ne...`
- Art. 40^2 alin. (7^1) -> Art. 18^3 alin. (2): `...ivit art. 18^1 alin. (3) și (12) , respectiv art. 18^3 alin. (2) și (9) , în costurile totale excedentare ale îndatorării nededus...`
- Art. 40^2 alin. (7^1) -> Art. 18^3 alin. (2): `...ite potrivit art. 18^1 alin. (3) și (12) sau art. 18^3 alin. (2) și (9) , în costurile totale excedentare ale îndatorării nededus...`
- Art. 40^2 alin. (9) -> Art. 27: `...urs valutar, reportate potrivit prevederilor art. 27 , prevederi în vigoare până la data de 31 decembrie 2017 inclusi...`
- Art. 40^2 alin. (9) -> Art. 27: `...urs valutar, reportate potrivit prevederilor art. 27 în vigoare până la data de 31 decembrie 2017 inclusiv, sunt inte...`
- Art. 45 alin. (23) -> Art. 18^3 alin. (2): `...cepe în anul 2025, trimiterea la prevederile art. 18^3 alin. (2) și (9) din cadrul art. 40^2 se consideră efectuată la prevederil...`
- Art. 68 alin. (5) -> Art. 27 alin. (7): `...pentru împrumuturile în valută, prevăzută la art. 27 alin. (7) lit. b) ; o) cheltuielile efectuate de utilizator, reprezentând ...`
- Art. 133 alin. (14) -> Art. 120: `...e reguli: a) prin excepție de la prevederile art. 120 , termenul de depunere a declarației unice privind impozitul pe ...`

### References to Repealed Paragraphs (12 candidates, showing first 10)
- Art. 56 alin. (1^3) -> Art. 56 alin. (2^2): `...ile care efectuează cheltuieli potrivit alin. (2^2) și sponsorizări au obligația de a depune declarația informa...`
- Art. 56 alin. (1^3) -> Art. 56 alin. (1^1): `...strat cheltuielile respective, potrivit alin. (1^1) și (2^2) , incluzând, după caz, și beneficiarii sumelor rep...`
- Art. 56 alin. (2^3) -> Art. 56 alin. (2^1): `...formularului de redirecționare potrivit alin. (2^1) , impozitul pe veniturile microîntreprinderilor datorat al ...`
- Art. 133 alin. (28) -> Art. 68^1 alin. (7): `...5% din impozitul pe venit, stabilit potrivit art. 68^1 alin. (7) , art. 72 alin. (8) , art. 101 alin. (12), art. 123 alin. (3) și...`
- Art. 133 alin. (28) -> Art. 72 alin. (8): `...nit, stabilit potrivit art. 68^1 alin. (7) , art. 72 alin. (8) , art. 101 alin. (12), art. 123 alin. (3) și (4) , art. 130 alin...`
- Art. 133 alin. (28) -> Art. 123 alin. (3): `...) , art. 72 alin. (8) , art. 101 alin. (12), art. 123 alin. (3) și (4) , art. 130 alin. (7)-(9) , precum și procedura de aplicar...`
- Art. 133 alin. (28) -> Art. 130 alin. (7): `... 101 alin. (12), art. 123 alin. (3) și (4) , art. 130 alin. (7)-(9) , precum și procedura de aplicare a prevederilor corespunzăt...`
- Art. 133 alin. (28) -> Art. 130 alin. (10): `... corespunzătoare, prevăzută la art. 123^1 și art. 130 alin. (10) , în vigoare până la data de 31 decembrie 2023, pentru susținere...`
- Art. 291 alin. (3^5) -> Art. 291 alin. (3): `...prietate pentru locuințele prevăzute la alin. (3) lit. c) pct. 3 , autentificate începând cu data de 1 ianuar...`
- Art. 291 alin. (3^5) -> Art. 291 alin. (3): `...prietate pentru locuințele prevăzute la alin. (3) lit. c) pct. 3 ; c) să înscrie în actele juridice între vii...`

### References to Missing Articles (0 candidates, showing first 10)

### Repeated Words (0 candidates, showing first 10)
