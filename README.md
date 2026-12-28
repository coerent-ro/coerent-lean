# Coerent · Codul fiscal în Lean 4

[English](#english) · [coerent.ro](https://coerent.ro/) · [Demonstrații și definiții](lean/RoFiscal/) · [Surse](provenance/manifest.jsonl)

Aici poți verifica regulile fiscale, datele pe care le folosesc și demonstrațiile în Lean. De exemplu, [calculul dividendelor](lean/RoFiscal/Articles/Art94_97.lean) arată cum se schimbă impozitul și contribuția la sănătate. O demonstrație verifică rezultatul pentru datele și regulile alese. Aplicabilitatea lor la situația ta trebuie verificată separat.

[Textele capturate](data/raw/) și [datele prelucrate](data/processed/) însoțesc [registrul de surse](lean/RoFiscal/Resolve/). Pentru o revizie, actualizează sursele, definițiile și demonstrațiile afectate, apoi verifică [datele pentru model](scripts/MODEL_INPUTS.md) și traducerile. Păstrează formularea actelor normative și identificatorii originali.

Folosește Python 3.14 și [elan](https://github.com/leanprover/elan). Rulează comenzile de mai jos din rădăcina proiectului. Nu ai nevoie de cont sau de chei API.

Pentru [normele de venit din 2026](data/raw/county_norms_2026/), rulează `python -m scripts.build_county_norms --check` cu `pdftotext` din Poppler 26.10.0. Comanda verifică offline amprentele SHA-256 ale listei ANAF și ale celor 42 de PDF-uri, apoi compară textul extras din fiecare pagină cu [datele publicate](data/processed/county_norms_2026/).

## English

This repository holds the Romanian tax rules, their [Lean proofs](lean/RoFiscal/), the [source records](provenance/manifest.jsonl) and the typed inputs for each calculation. The [dividend calculation](lean/RoFiscal/Articles/Art94_97.lean) is one place to start. A proof checks the computation for the chosen facts and rules. It cannot establish whether those facts apply to a taxpayer.

Use Python 3.14 and [elan](https://github.com/leanprover/elan). From the repository root, build the library and check the exported calculation schemas offline.

```sh
python3.14 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
(cd lean && lake build RoFiscal)
python -m scripts.build_rule_catalog --check
python -m unittest scripts.test_model_inputs
python -m scripts.export_model_inputs --output model-inputs.json
```

For the [2026 income norms](data/raw/county_norms_2026/), run `python -m scripts.build_county_norms --check` with Poppler 26.10.0's `pdftotext`. This offline check verifies the SHA-256 digests of the ANAF directory and all 42 PDFs, then compares each page's extracted text with the [published data](data/processed/county_norms_2026/).

For each legal revision, update the [captured sources](data/raw/), [processed data](data/processed/) and affected Lean definitions and proofs together. Follow the [export guide](scripts/MODEL_INPUTS.md) to review arguments, units, defaults, source references and both languages. The [coverage file](app/data/coverage.json) records the first publication date of each area.

## Licență · License

Codul și demonstrațiile sunt disponibile sub [Apache 2.0](LICENSE). Documentele terților își păstrează condițiile de utilizare.

Code and proofs are available under [Apache 2.0](LICENSE). Third-party documents, including the [DVNS Law](https://github.com/dg996/dvns-law) reference, retain their own terms.
