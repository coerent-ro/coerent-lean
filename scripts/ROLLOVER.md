# Yearly rollover

How to carry the model from one year into the next. Each value below is a dated legal parameter
(`data/parameters/*.json`) or a stored text that one act publishes per period. Until the act is stored, a
rule that needs the value answers `pendingAct <parameter> <first day without value>`, and where the rule
reads it with `Schedule.evalOr` it computes with a value the user gives. Rollover replaces that answer
with the stored value.

Run every command from the root of this repository unless a step names the web repository. `Y` is the
year that has just ended. Store a law text only through the scripts named here, with its source address,
fetch time and SHA-256. Never type a value from memory: every parameter step quotes the stored text that
`python -m scripts.build_parameters` finds.

## 1. The BNR euro rate of 31 December

The bank publishes the year in one XML file. The rate of the last banking day of `Y` is the
`bnrYearEndEurRate` step from 31 December `Y`.

1. Fetch the file and add its feed:

   ```
   python -m scripts.fetch_batch_a --bnr-year-end Y
   ```

   Correct result: one line `BNR Y: HTTP 200 | ... | Y-12-31 EUR=<rate> (ron4=<rate x 10000>)`. The
   script writes `data/raw/batch_a/bnr_nbrfxratesY.xml` and the feed `bnr_Y_annual_eur_xml` in
   `data/processed/fx_official_feeds.json`. It stops with an error when the file's last day is not
   31 December, and writes nothing then.

2. Pin the feed in Lean. Copy the `bnr_2024_annual_eur_xml` record of `fxOfficialFeedPins` in
   `lean-poc/RoFiscal/Corpus/BatchAProvenance.lean`, set `feedId`, `label`, `relRawPath`, the two digests from the
   feed's `source.raw_sha256` and `source.text_sha256`, `rateRon4` and `rateDay`. Raise the count in
   `fxOfficialFeedPins_count` and in `scripts/verify_tier1_cross_lane.py` (`fxOfficialFeedPins.length`).

3. Check the feed against its file and its Lean pin:

   ```
   python -c "import sys; sys.path.insert(0, 'scripts'); import legislative_ci as ci; r = ci.check_batch_a_provenance(); print(r['passed'], r['fx_rates_verified'])"
   ```

   Correct result: `True`, and `bnr_Y_annual_eur_xml_eq_stored_xml: True` in the list. The check reads
   every `bnr_<year>_annual_eur_xml` feed, compares its stated rate with the last day of its XML file and
   requires one Lean pin per feed.

4. Add the step to `data/parameters/exchange.json` and move `published_before` to 31 December `Y+1`:

   ```json
   {"from": "Y-12-31", "value": "<rate>", "act": "Banca Națională a României",
    "provision": "cursul de referință EUR din 31.12.Y",
    "evidence": [{"file": "fx_official_feeds.json", "quote": "<rate>"},
                 {"file": "fx_official_feeds.json", "quote": "https://curs.bnr.ro/files/xml/years/nbrfxratesY.xml"}]}
   ```

5. Regenerate: `python -m scripts.build_parameters`. Correct result: `<n> parameters, 2 files written`
   (`lean-poc/RoFiscal/Parameters/ExchangeRates.lean` and `reports/parameters.md`).

## 2. Council decisions of the stored cities, in January

The building and land tax of the stored cities needs the council decision of each fiscal year.
`councilSupplementaryRate` in `data/parameters/local.json` ends with `published_before` on 1 January of
the first year without a stored decision. `assessProperty` (`lean-poc/RoFiscal/Articles/LocalProperty.lean`)
answers that year with `pendingAct "councilSupplementaryRate"`.

1. For each city in `data/local_tax/cities_2026.csv`, find the council decision (HCL) that sets the rates
   for `Y+1` and record it as the 2026 rows are recorded: rates in a `cities_<Y+1>.csv` row, the decision,
   its address and digest in `sources_<Y+1>.csv`. `data/local_tax/README.md` describes every column.
2. Add the `councilSupplementaryRate` step from 1 January `Y+1` with its evidence, and move
   `published_before` to 1 January `Y+2`. Regenerate with `python -m scripts.build_parameters`.
3. Regenerate the city table: `python scripts/build_municipal_rates.py`. Correct result: no output, and
   `lean-poc/RoFiscal/Parameters/MunicipalRates.lean` changes only in the rows whose decision changed. The script
   stops on a rate outside 0.08% to 0.2% or below the prior year's rate.

Today the table, `app/backend/municipal.py` (`YEAR = "2026"`) and `assessProperty` hold one fiscal year
(`schedule2026`). A second stored year needs a schedule per year in that generator and module before
step 3. Until then, keep 2026 and leave later years pending.

## 3. A new minimum wage decision, if one appears

The government decision (HG) sets the gross minimum wage from a named day. `minimumGrossWage` in
`data/parameters/payroll.json` keeps its last value until a later act changes it, so a year without a new
decision needs nothing.

1. Store the decision through `scripts/fetch_batch_a.py`: add it to `collect_batch_a_acts` as `HG nr.
   146/2026` is added (address, file name, a `require` on the words that carry the amount and the day,
   the act record). Run `python -m scripts.fetch_batch_a --acts-only`. Correct result: the act's line in
   `=== BATCH A STANDALONE ACTS (14) ===` with `HTTP 200` and its digests. A new act raises the Batch A count
   of 14 in `scripts/legislative_ci.py` (`check_batch_a_provenance`), in `batchAActPins_count`, in
   `scripts/verify_tier1_cross_lane.py`, and needs its `batchAActPins` record.
2. Add the step to `minimumGrossWage` with the quote of the amount and the start day. Regenerate with
   `python -m scripts.build_parameters`.
3. Build Lean (section 7). The build stops at `generalMinWageBani_eq`
   (`lean-poc/RoFiscal/Calculations/Payslip.lean`), which states every stored wage and its start day. Add the
   new step to that theorem and to the wage constants of `Corpus/BatchAProvenance.lean`.

## 4. The meal voucher order of each semester

A joint order of the Ministry of Finance and the Ministry of Labour sets the highest value of a meal
voucher for a semester. `mealVoucherMaximumValue` in `data/parameters/payroll.json` holds one step per
order. Store the order as in section 3, step 1, add its step from the first month it names with the quote
of the amount, and regenerate with `python -m scripts.build_parameters`.

## 5. The local tax inflation rate

Councils index the local tax amounts each year by the inflation rate of the previous fiscal year
(Codul fiscal art. 491 alin. (1^1) from 11 December 2026). `localTaxInflationRate` in `data/parameters/local.json` holds the rate an act
states, and `published_before` marks the first year without one. When the act that states the next rate
is stored, add its step with the quote of the rate, move `published_before` one year on, and regenerate.

## 6. A new snapshot of the Fiscal Code and the new law date

The model answers a date after the snapshot with the law in force on the snapshot and marks the answer as
projected. Three places hold the snapshot date and must move together:

- `snapshot_date` in `scripts/process_fiscal_code.py` (written into `data/processed/fiscal_code_official.json`);
- `snapshotDay` in `lean-poc/RoFiscal/Corpus/CF.lean`, which `scripts/gen_lean_corpus.py` writes from that file;
- `FC_LOOKUP_KNOWLEDGE_CUT` in `app/backend/corpus.py`, the day the last stored amendment applies from.

1. See what changed on the portal:

   ```
   python scripts/legislative_ci.py --check-live --out /tmp/check-live.json
   ```

   Correct result: `unchanged` is false, and `article_diff` lists the added, removed and changed articles.

2. Store each consolidation the portal published since the last stored one: add its document number and
   its first and next day to `CONSOLIDATIONS` in `scripts/build_dated_fiscal_code_articles.py`, then run
   `python -m scripts.build_dated_fiscal_code_articles`. Correct result: one line per consolidation,
   `<day>: <n> articles from <address>`, and `--check` exits 0 afterwards.

3. Replace the main snapshot. The repository has no fetch command for it: save the portal page
   `https://legislatie.just.ro/Public/DetaliiDocument/171282` as
   `data/raw/legislatie_just_ro_171282.html`, set the snapshot date, and run the generators in order:
   `python -m scripts.process_fiscal_code`, `python -m scripts.gen_lean_corpus`,
   `python -m scripts.gen_lean_titles`, `python -m scripts.gen_fc_versions`. Then set
   `FC_LOOKUP_KNOWLEDGE_CUT`. Model every new dated text as a dated branch of its rule.

## 7. Generators, build and checks

After every section, from the root of this repository:

```
python -m scripts.build_parameters --check
python -m scripts.build_rule_catalog --check
(cd lean-poc && lake build RoFiscal rofiscal)
python -m unittest scripts.test_model_inputs
```

Correct result: the two checks print nothing and exit 0, the build ends with `Build completed
successfully` and no `sorry` or new warning, and the unit test passes. When the catalog check reports
drift, run `python -m scripts.build_rule_catalog` and commit the tables.

`reports/parameters.md` is the review sheet of every parameter, window and source. Have it read once
after the rollover.

## 8. Boundary test and golden record, in the web repository

The web repository pins this one as its submodule `law`.

1. Add rows for the new year to `app/tests/boundary_cases.json`: for each calculation whose value changed,
   the first day of the new value and the last day of the old one. Then run:

   ```
   python -m pytest -p no:cacheprovider app/tests/test_boundary_dates.py
   ```

   Correct result: `1 passed`. A failure lists the row, the expected outcome and the answer.

2. Replay the recorded answers:

   ```
   python scripts/golden.py replay golden/baseline.jsonl.gz --workers 6
   ```

   Correct result: every changed answer is listed in `golden/intended.tsv` (case, phase, law, note).
   List each answer the rollover changes on purpose there, with the act that changes it.

3. Record the new baseline once the replay is accepted:

   ```
   python scripts/golden.py record golden/baseline.jsonl.gz
   ```
