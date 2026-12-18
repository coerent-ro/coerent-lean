# Related acts / Acte conexe

The [source manifest](../../../app/data/related_sources.json) supplements the batch A to D captures. The HTML digests refer to the uncompressed HTTP responses. The generator checks those bytes, indexes portal articles and annexes or PDF pages, and produces a separate text digest. The Civil Code capture dated 3 May 2026 supersedes the older portal page for the public viewer. The older evidence remains in batch D.

[Lista surselor](../../../app/data/related_sources.json) completeaza arhivele A-D. Amprentele HTML se refera la continutul HTTP decomprimat. Generatorul verifica acele date, indexeaza articolele si anexele de pe portal sau paginile PDF si calculeaza separat amprenta textului. Pentru afisarea Codului civil se foloseste forma din 3 mai 2026. Sursa veche ramane in arhiva D.

Run from the root with the application dependencies installed. / Ruleaza din radacina proiectului dupa instalarea dependentelor aplicatiei.

```sh
python -m pip install lxml==6.2.1 pypdf==7.3.1
python -m scripts.build_law_texts
python -m scripts.build_law_texts --check
python -m pytest -q app/tests/test_related_law_texts.py
```

`full_text` means the textual content of the pinned document. `text_only` flags images or interactive content that the extraction does not cover. An annex published separately has its own source URL and digest on its direct link. For example, `/api/law/omf_987_2026/annex_1` opens the procedure. An ANAF appeal decision illustrates the circumstances and law of that case only.

`full_text` indica textul documentului arhivat. `text_only` semnaleaza imagini sau continut interactiv care lipsesc din textul extras. O anexa publicata separat are propria adresa si propria amprenta la accesarea directa. De exemplu, `/api/law/omf_987_2026/annex_1` deschide procedura. O decizie ANAF de solutionare a unei contestatii ilustreaza doar faptele si legea aplicabile acelui caz.

## Double taxation treaties / Conventii de evitare a dublei impuneri

The [ANAF directory](https://static.anaf.ro/static/10/Anaf/AsistentaContribuabili_r/Conventii/Conventii.htm) links country rows to treaties, earlier texts, protocols, suspension orders and MLI syntheses. The [supplement](treaties/index.json) records the verified addresses of additional captures, including corrections for broken or absent links. A synthesis is a reading aid. Use the original instruments to determine applicable law. The UK synthesis belongs to the previous treaty.

[Lista ANAF](https://static.anaf.ro/static/10/Anaf/AsistentaContribuabili_r/Conventii/Conventii.htm) grupeaza pe tari conventiile, versiunile anterioare, protocoalele, ordinele de suspendare si textele sintetizate MLI. [Suplimentul](treaties/index.json) pastreaza adresele verificate ale celorlalte documente, inclusiv atunci cand legatura lipseste sau este incorecta. Textul sintetizat ajuta la lectura. Verifica actele originale pentru a stabili ce prevederi se aplica. Textul sintetizat pentru Regatul Unit priveste conventia anterioara.

Open `/api/law/dtt/DE` for the whole German instrument, `DE.12` for the royalties article or `AT.protocol_1` for the Austrian protocol. The country directory lists all available IDs. Capture dates identify the evidence. Application dates belong to individual instruments. Some ratification decrees contain omissions in the published source, flagged with `text_only`. When printed article numbers overlap or the end of the document includes signatures and protocols, consult the full document. PDF pages use IDs such as `GB.page_1`.

Deschide `/api/law/dtt/DE` pentru textul integral publicat pentru Germania, `DE.12` pentru articolul despre redevente sau `AT.protocol_1` pentru protocolul cu Austria. Lista tarilor include toti identificatorii disponibili. Data arhivarii identifica sursa. Datele de aplicare sunt indicate pentru fiecare document. Unele decrete de ratificare au omisiuni in sursa publicata, semnalate prin `text_only`. Cand numerele articolelor se repeta sau finalul cuprinde semnaturi si protocoale, consulta documentul integral. Pentru paginile PDF foloseste identificatori precum `GB.page_1`.

```sh
python -m scripts.build_treaty_texts
python -m scripts.build_treaty_texts --check
python -m pytest -q app/tests/test_treaty_texts.py
```

## Dated Fiscal Code articles / Articole din Codul fiscal la o data precisa

The official consolidations of [15 March 2025](https://legislatie.just.ro/Public/DetaliiDocument/294553) and [25 February 2026](https://legislatie.just.ro/Public/DetaliiDocument/306994) support reviewed articles 68 and 282. The first interval ends before 4 April 2025 and the second before 1 March 2026. For example, `/api/law/fiscal_code/68.2025-03-15` returns the complete article. The `corpus_lookup` proof checks the selected article or paragraph digest, the date range and the source digest. A paragraph missing from a complete article has a distinct result from an unavailable date.

Formele oficiale consolidate la [15 martie 2025](https://legislatie.just.ro/Public/DetaliiDocument/294553) si [25 februarie 2026](https://legislatie.just.ro/Public/DetaliiDocument/306994) sustin articolele verificate 68 si 282. Primul interval se incheie inainte de 4 aprilie 2025, al doilea inainte de 1 martie 2026. De exemplu, `/api/law/fiscal_code/68.2025-03-15` returneaza articolul integral. Demonstratia `corpus_lookup` verifica amprenta articolului sau alineatului, perioada si amprenta sursei. Lipsa unui alineat dintr-un articol complet si lipsa unei versiuni pentru data ceruta au rezultate distincte.

```sh
python -m scripts.build_fc_archives
python -m scripts.build_fc_archives --check
(cd lean-poc && lake build RoFiscal.L1.Archives)
```

The consolidations of [1 January 2025](https://legislatie.just.ro/Public/DetaliiDocument/292576), 15 March 2025 and [31 December 2025](https://legislatie.just.ro/Public/DetaliiDocument/305349) give the text of articles 17, 18^1, 19, 20, 25, 31, 47, 48, 51, 52, 67, 83, 84, 84^1, 85, 97, 99, 100, 101, 107, 108, 109, 110, 111, 115, 116, 117, 123, 174, 183, 310, 316, 457, 458, 489, 491 and 500^2 during 2025. Article 68^3 entered the Code on 1 January 2026, so none of them holds it. [The source list](fiscal_code_consolidations.json) records each address, the SHA-256 of the uncompressed response and the time of the fetch. The capture of 15 March 2025 predates the list, so its fetch time is unknown. The texts are in `data/processed/fiscal_code_dated_articles.json`.

Formele consolidate la [1 ianuarie 2025](https://legislatie.just.ro/Public/DetaliiDocument/292576), 15 martie 2025 și [31 decembrie 2025](https://legislatie.just.ro/Public/DetaliiDocument/305349) conțin textul articolelor 17, 18^1, 19, 20, 25, 31, 47, 48, 51, 52, 67, 83, 84, 84^1, 85, 97, 99, 100, 101, 107, 108, 109, 110, 111, 115, 116, 117, 123, 174, 183, 310, 316, 457, 458, 489, 491 și 500^2 din cursul anului 2025. Articolul 68^3 a fost introdus în Cod la 1 ianuarie 2026, deci lipsește din toate trei. [Lista surselor](fiscal_code_consolidations.json) păstrează fiecare adresă, amprenta SHA-256 a răspunsului necomprimat și momentul preluării. Forma din 15 martie 2025 a fost arhivată înaintea listei, deci momentul preluării ei nu este cunoscut. Textele se află în `data/processed/fiscal_code_dated_articles.json`.

```sh
python -m scripts.build_dated_fiscal_code_articles
python -m scripts.build_dated_fiscal_code_articles --check
```

## Dates and figures / Date si imagini

`published_on` is the Gazette date. `consolidated_as_of` is the version selected on the Portal. `captured_on` records the retrieval when known. The viewer prefers the consolidation date, then publication, then capture. Check commencement provisions separately. Decision 439/2016 gives only a year. No day is inferred.

`published_on` indica data publicarii in Monitorul Oficial. `consolidated_as_of` indica versiunea selectata pe portal. `captured_on` indica data preluarii, cand este cunoscuta. Afisarea foloseste in ordine data consolidarii, a publicarii sau a preluarii. Verifica separat prevederile de intrare in vigoare. Pentru Decizia 439/2016 se cunoaste numai anul.

`source_images` links to the original figures with individual SHA-256 digests. The [manifest](figures/index.json) covers the Portal JPEGs. HG 1393/2024 embeds its two diagrams in PDF pages 7 and 8. The text digest excludes images. Inspect the original for formulae, charts and form layouts.

`source_images` ofera legaturi catre imaginile originale cu amprente SHA-256 individuale. [Lista](figures/index.json) acopera imaginile JPEG de pe portal. HG 1393/2024 include doua scheme la paginile 7 si 8 din PDF. Amprenta textului exclude imaginile. Consulta originalul pentru formule, scheme si structura formularelor.

## Annual reciprocity notices / Informari anuale privind reciprocitatea

The [2026 notices](treaties/annual_notices.json) are separate from the treaties. The [first notice](https://static.anaf.ro/static/10/Anaf/AsistentaContribuabili_r/Conventii/InformareCEDI_MentinereCotaZero_AU_PL.pdf) covers Austria and Poland. The [second notice](https://static.anaf.ro/static/10/Anaf/AsistentaContribuabili_r/Conventii/InformareCEDI_MentinereCotaZero.pdf) covers Switzerland, Germany, Hong Kong and the Netherlands. Use the complete notice, such as `DE.reciprocity_2026`, to check the scope and conditions of any exemption. These captures do not establish later years.

[Informarile pentru 2026](treaties/annual_notices.json) sunt documente separate de conventii. [Prima informare](https://static.anaf.ro/static/10/Anaf/AsistentaContribuabili_r/Conventii/InformareCEDI_MentinereCotaZero_AU_PL.pdf) priveste Austria si Polonia. [A doua informare](https://static.anaf.ro/static/10/Anaf/AsistentaContribuabili_r/Conventii/InformareCEDI_MentinereCotaZero.pdf) priveste Elvetia, Germania, Hong Kong si Olanda. Consulta documentul integral, de exemplu `DE.reciprocity_2026`, pentru a verifica domeniul si conditiile scutirii. Aceste documente nu confirma scutiri pentru anii urmatori.
