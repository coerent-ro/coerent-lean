# 2026 municipal property tax / Impozit local pe proprietate in 2026

[City schedules / Grile locale](cities_2026.csv) · [Evidence / Surse](sources_2026.csv) · [Lean rates / Cote în Lean](../../lean/RoFiscal/Parameters/MunicipalRates.lean) · [Assessment / Calcul](../../lean/RoFiscal/Articles/LocalProperty.lean)

## Land tariff checks / Verificarea tarifelor pentru teren

The [Fiscal Code, Arts. 465(2) and 489](https://static.anaf.ro/static/10/Anaf/legislatie/Cod_fiscal_norme_2023.htm) gives base bands in lei per hectare and permits local increases. [Art. 491(1) as amended for 2026](https://www.senat.ro/legis/PDF/2025/25L613OG.PDF?nocache=true#page=7) provides for indexation. The loader rejects rates below the base band. Above it, the municipality, SIRUTA, decision, rank, zone and exact final amount must match the [recorded review](reviewed_land_2026.json) and the decision citations in [sources](sources_2026.csv). This checks consistency with the recorded schedules. It cannot establish the legality of indexation or increases, or whether every amendment was captured. Run `python -m scripts.build_municipal_rates --check` after building Lean to compare the base bands with the national rule.

[Codul fiscal, art. 465 alin. (2) și art. 489](https://static.anaf.ro/static/10/Anaf/legislatie/Cod_fiscal_norme_2023.htm) stabilește intervalele de bază în lei pe hectar și permite majorări locale. [Art. 491 alin. (1), în forma aplicabilă în 2026](https://www.senat.ro/legis/PDF/2025/25L613OG.PDF?nocache=true#page=7), prevede indexarea. La import se resping tarifele sub minim. Peste maxim, localitatea, codul SIRUTA, hotărârea, rangul, zona și suma finală trebuie să corespundă exact [datelor verificate](reviewed_land_2026.json) și hotărârilor citate în [surse](sources_2026.csv). Verificarea privește concordanța cu grilele înregistrate. Nu confirmă legalitatea indexării sau a majorărilor și nici includerea tuturor modificărilor. După compilarea Lean, rulează `python -m scripts.build_municipal_rates --check` pentru compararea intervalelor cu regula națională.

[Craiova HCL 496/2025, section II.a, page 7](https://www.primariacraiova.ro/ro/info/695f66f69d9cc811193031.pdf#page=7) lists the indexed bands and the adopted 2026 rates in separate columns. The final column gives 19,785, 14,957, 10,235 and 4,862 lei/ha in zones A–D.

[HCL Craiova 496/2025, secțiunea II.a, pagina 7](https://www.primariacraiova.ro/ro/info/695f66f69d9cc811193031.pdf#page=7) prezintă în coloane separate intervalele indexate și tarifele adoptate pentru 2026. Ultima coloană indică 19.785, 14.957, 10.235 și 4.862 lei/ha pentru zonele A–D.

For individual owners, [Iași HCL 507/2025, page 23](https://dfpl.primaria-iasi.ro/Docs/HCL_507_2025.pdf#page=23) gives 14,600, 10,874, 7,457 and 3,574 lei/ha for zones A–D in section III.1.1.2. The preceding table applies to legal entities. [Constanța HCL 462/2025, Annex 2](https://www.spit-ct.ro/hotarare/hcl-nr-462_23-12-2025-privind-stabilirea-impozitelor-si-taxelor-la-nivelul-municipiului-constanta-in-anul-2026/), chapter I, Art. 1(2), gives 17,849, 11,244, 7,693 and 3,657 lei/ha for individuals. The increase in paragraph (7) applies only to paragraphs (3)–(5).

Pentru persoane fizice, [HCL Iași 507/2025, pagina 23](https://dfpl.primaria-iasi.ro/Docs/HCL_507_2025.pdf#page=23) prevede la secțiunea III.1.1.2 tarife de 14.600, 10.874, 7.457 și 3.574 lei/ha pentru zonele A–D. Tabelul anterior se aplică persoanelor juridice. [HCL Constanța 462/2025, anexa 2](https://www.spit-ct.ro/hotarare/hcl-nr-462_23-12-2025-privind-stabilirea-impozitelor-si-taxelor-la-nivelul-municipiului-constanta-in-anul-2026/), capitolul I, art. 1 alin. (2), prevede pentru persoane fizice tarife de 17.849, 11.244, 7.693 și 3.657 lei/ha. Majorarea de la alin. (7) se aplică doar alin. (3)–(5).

## Scope / Acoperire

The 14 December 2026 review covers Bucharest and the other 40 county seats. The chat calculator accepts the 33 with a residential schedule and all four land tariffs. Use the main city only, including any Bucharest sector. A neighbouring or attached locality can have a different fiscal rank. The taxpayer supplies the fiscal zone from the municipal zoning decision.

Analiza din 14 decembrie 2026 acopera Bucurestiul si celelalte 40 de resedinte de judet. Chatul accepta cele 33 de orase pentru care avem atat cotele rezidentiale, cat si tarifele de teren din toate cele patru zone. Calculul acopera orasul propriu-zis, inclusiv orice sector din Bucuresti. Localitatile invecinate sau componente pot avea alt rang fiscal. Contribuabilul indica zona fiscala din hotararea de zonare.

The result estimates the annual tax before early payment discounts for a sole individual owner on 31 December 2025. It excludes relief, individual penalties, mixed use and special floor types. Verify the local assessment and amendments. [OUG 9/2026, Art. VIII](https://legislatie.just.ro/Public/DetaliiDocument/307948) allowed councils to revise increases. The proof checks the calculation using the transcribed schedules. It cannot certify that every amendment was found.

Rezultatul estimeaza impozitul anual inainte de bonificatii pentru persoana fizica proprietar unic la 31 decembrie 2025. Calculul exclude facilitatile, penalizarile individuale, destinatia mixta si nivelurile cu regim special. Verifica decizia de impunere si modificarile locale. OUG 9/2026, art. VIII a permis revizuirea majorarilor. Demonstratia verifica rezultatul pe baza datelor transcrise. Pot lipsi modificari ulterioare.

## Records / Date

| Field / Camp | English | Romana |
| --- | --- | --- |
| `uat_siruta`, `rank` | [INS SIRUTA, S1 2026](https://data.gov.ro/dataset/siruta_s1-2026) identifier and locality rank under [Law 351/2001, Annex II, 3.8](https://legislatie.juridice.ro/act/d677a2aceec9). | Identificator INS si rangul localitatii conform Legii 351/2001, anexa II, pct. 3.8. |
| `decision`, `citation` | Join by SIRUTA. The decision identifies the schedule. A citation marks a source to show in chat. Other records document prior years and incomplete cases. The digest identifies a PDF when available. | Leaga fisierele prin SIRUTA. Hotararea identifica grila. Citatia marcheaza sursa afisata in chat. Celelalte randuri documenteaza anii anteriori si cazurile incomplete. Amprenta identifica documentul PDF cand este disponibila. |
| `home_pct`, `prior_pct` | Residential rates in percent for 2026 and 2025, before separate increases. The [national rules](../../lean/RoFiscal/Articles/Art457.lean) check the rate floor and apply the building inputs and age adjustment. | Cotele rezidențiale în procente pentru 2026 și 2025, înainte de majorările separate. [Regulile naționale](../../lean/RoFiscal/Articles/Art457.lean) verifică pragul cotei și aplică datele clădirii și reducerea pentru vechime. |
| `land_a` … `land_d` | Final lei/ha for urban land registered with buildings. Multiply by taxable m² and divide by 10,000. No further indexation. Round the two taxes separately. | Tarife finale in lei/ha pentru teren intravilan la categoria curti-constructii. Inmulteste cu suprafata impozabila in m² si imparte la 10.000. Fara alta indexare. Rotunjeste separat cele doua impozite. |

## Local increases / Majorari locale

Use `ordinary` for a lawful domicile under standard conditions. The calculator blocks unconfirmed or overlapping treatments.

Alege `ordinary` pentru domiciliul cu constructie autorizata in conditii obisnuite. Calculul se opreste pentru situatii neclare sau cumulate.

| Rule / Regula | English | Romana |
| --- | --- | --- |
| [Cluj-Napoca, art. 5(3)](https://primariaclujnapoca.ro/consiliu-local/hotarare-de-consiliu/hotararea-760-din-2025/) · `permit` | `permitBreach` adds 20% for noncompliance with the permit. `unpermitted` adds 50% for construction without one. | `permitBreach` adauga 20% pentru nerespectarea autorizatiei. `unpermitted` adauga 50% pentru constructie fara autorizatie. |
| [Oradea, anexa 1, cap. II, pct. 2-4](https://mol.oradea.ro/storage/49927/HCL-854_25.pdf#page=8) · `domicile` | `firstOther` and `laterOther` add 25% outside the domicile, except `statutoryInheritance`. `unpermitted` adds 50% for unauthorized construction or extension until regularized. `sewerIncrease` adds 50% where there is no sewer contract despite a public network and gravity discharge without owner investment. Exclude compliant advanced treatment with required permits. | `firstOther` si `laterOther` adauga 25% pentru alta locuinta decat domiciliul, cu exceptia mostenirii legale (`statutoryInheritance`). `unpermitted` adauga 50% pentru constructii sau extinderi fara autorizatie pana la intrarea in legalitate. `sewerIncrease` adauga 50% daca lipseste contractul de canalizare desi exista retea publica si evacuarea gravitationala este posibila fara investitii proprii. Se excepteaza epurarea avansata conforma cu autorizatiile necesare. |
| [Ploiesti, anexa 1, pct. 4](https://ploiesti.ro/wp-content/uploads/2025/12/744_29.12.2025_anexa_1_impozitul-si-taxa-pe-cladiri.pdf#page=5) · `ordinal` | `firstOther` uses 0.15%, `laterOther` 0.2%, `statutoryInheritance` the base rate. Order local homes by acquisition year. With multiple homes and no matching domicile, treat the first as domicile. | `firstOther` foloseste 0,15%, `laterOther` 0,2%, iar `statutoryInheritance` cota de baza. Ordoneaza locuintele din oras dupa anul dobandirii. Daca sunt mai multe si niciuna nu corespunde domiciliului, prima este asimilata domiciliului. |

## Slobozia

[HCL 454/2025](https://portal.municipiulslobozia.ro:4443/Public/Download?id=0d8852bf66cc4ac180df77161a00d122) sets the 2026 residential rate at 0.08% in Art. 1(b), page 3. Annex 1, page 11, gives rank II tariffs of 9,510, 6,636, 4,201 and 2,223 lei/ha in zones A–D for urban land with buildings. [HCL 321/2024](https://portal.municipiulslobozia.ro:4443/Public/Download?id=b11e188dc2324995a2b2060b43c23f60#page=3) confirms the same residential rate for 2025. [HCL 230/2026](https://portal.municipiulslobozia.ro:4443/Public/Download?id=79f3e4c0b92c470089ea7a49b138df13#page=2) preserves the prior-year floor. Its zone B change applies to forest land. The [council register](https://portal.municipiulslobozia.ro:4443/RegistruHotDisp?Type=hcl&Year=2026) reviewed on 15 December listed decisions through 4 December. The [11 December agenda](https://municipiulslobozia.ro/anunturi-consiliul-local/sedinte/2026/12/11/de-indata-11-dec/) listed no further tax change. Coverage excludes Bora and Slobozia Noua.

[HCL 454/2025](https://portal.municipiulslobozia.ro:4443/Public/Download?id=0d8852bf66cc4ac180df77161a00d122) stabileste la art. 1 lit. b), pagina 3, cota de 0,08% pentru locuinte in 2026. Anexa 1, pagina 11, indica pentru rangul II tarifele de 9.510, 6.636, 4.201 si 2.223 lei/ha in zonele A–D pentru teren intravilan cu constructii. [HCL 321/2024](https://portal.municipiulslobozia.ro:4443/Public/Download?id=b11e188dc2324995a2b2060b43c23f60#page=3) confirma aceeasi cota pentru locuinte in 2025. [HCL 230/2026](https://portal.municipiulslobozia.ro:4443/Public/Download?id=79f3e4c0b92c470089ea7a49b138df13#page=2) pastreaza pragul din anul anterior. Modificarea pentru zona B priveste terenul cu vegetatie forestiera. [Registrul consiliului](https://portal.municipiulslobozia.ro:4443/RegistruHotDisp?Type=hcl&Year=2026) verificat la 15 decembrie includea hotararile pana la 4 decembrie. [Ordinea de zi din 11 decembrie](https://municipiulslobozia.ro/anunturi-consiliul-local/sedinte/2026/12/11/de-indata-11-dec/) nu indica alte modificari fiscale. Calculul exclude Bora si Slobozia Noua.

## Excluded cities / Orase excluse

| City / Oras | Open question | De verificat |
| --- | --- | --- |
| Alexandria | Confirm April rates against the final December decision and obtain land tariffs. | Confirma cotele din aprilie prin hotararea finala din decembrie si obtine tarifele de teren. |
| Drobeta-Turnu Severin | The register link required login. Both schedules are missing. | Registrul a cerut autentificare. Lipsesc ambele grile. |
| Piatra Neamt | Missing 2025 home rate. | Lipseste cota din 2025 pentru locuinte. |
| Ramnicu Valcea | HCL 389 gives inconsistent lei/ha and lei/m² amounts. The recorded hectare column is blocked. | HCL 389 indica sume incompatibile in lei/ha si lei/mp. Coloana in lei/ha ramane blocata. |
| Resita | The city confirms 2026. Verify 2025 separately and obtain the land annex. | Primaria confirma 2026. Verifica separat 2025 si obtine anexa pentru teren. |
| Sfantu Gheorghe | Both decisions print `4.198.56` in zone C. Confirm the decimal separator before enabling the table. | Ambele hotarari indica `4.198.56` in zona C. Confirma separatorul zecimal inainte de activarea tabelului. |
| Slatina, Targu Jiu | Secondary observations only. Obtain the adopted annexes and prior rates. | Valori din surse secundare. Lipsesc anexele adoptate si cotele anterioare. |

## Updates / Actualizari

Verify the adopted decisions, amendments, prior rates and units before editing the CSV files. Set `home_rule`, `land_rule` (only `published` enables a schedule), rank and citations. Regenerate and test from the project root.

Verifica hotararile adoptate, modificarile, cotele anterioare si unitatile inainte de a modifica fisierele CSV. Completeaza `home_rule`, `land_rule` (doar `published` activeaza grila), rangul si sursele. Regenereaza si testeaza din radacina proiectului.

```sh
python3 -m scripts.build_municipal_rates
(cd lean && lake build RoFiscal)
python3 -m scripts.build_municipal_rates --check
python3 -m scripts.build_rule_catalog --check
python3 -m unittest scripts.test_wave5_generators.MunicipalLandReviewTests
```
