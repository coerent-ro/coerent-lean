# Export the fiscal model inputs / Exportă datele pentru modelul fiscal

## English

Use Python 3.14 with Pydantic 2.14.4 and the Lean version in `lean-poc/lean-toolchain`. Run these commands at the repository root.

```sh
(cd lean-poc && lake build RoFiscal)
python -m scripts.build_rule_catalog --check
python -m unittest scripts.test_model_inputs
python -m scripts.export_model_inputs --output /tmp/inputs.json
python -m scripts.export_model_inputs --check --output /tmp/inputs.json
```

When a declaration changes, review `app/backend/rules/entries.tsv` and `exports.tsv` and regenerate with `python -m scripts.build_rule_catalog`. Review the changes to `types.json` and `dependencies.tsv`. Update the input validators and both languages in the rule cards and field labels before repeating the checks.

The export keeps ordered Lean signatures, constructor fields, units, model schemas, bilingual descriptions, legal topics and source directories. To inspect one rule, run `jq '.rules.evalMinWage' /tmp/inputs.json`. Its `positions` connect each field key to its Lean type and unit. `labels` and `options` supply translations by key.

The hosted application uses these same schema builders and directories from the pinned revision. It formats the provider tools and adds instructions, user messages and any retrieved evidence at request time. The export needs no API key or user data.

## Română

Folosește Python 3.14 cu Pydantic 2.14.4 și versiunea Lean din `lean-poc/lean-toolchain`. Rulează comenzile de mai sus din rădăcina proiectului.

Când modifici o declarație, verifică `app/backend/rules/entries.tsv` și `exports.tsv`, apoi rulează `python -m scripts.build_rule_catalog`. Verifică modificările din `types.json` și `dependencies.tsv`. Actualizează validarea datelor, fișele regulilor și etichetele câmpurilor în ambele limbi înainte să repeți verificările.

Exportul păstrează ordinea argumentelor din semnăturile Lean, câmpurile constructorilor, unitățile, schemele modelului, descrierile bilingve, temele juridice și listele de surse. Pentru o singură regulă, rulează `jq '.rules.evalMinWage' /tmp/inputs.json`. În `positions` găsești tipul Lean și unitatea fiecărui câmp. În `labels` și `options` găsești traducerile după cheia câmpului.

Aplicația folosește aceleași funcții de generare a schemelor și aceleași liste din versiunea fixată. La fiecare cerere, adaptează instrumentele pentru furnizor și adaugă instrucțiunile, mesajele utilizatorului și eventualele surse consultate. Exportul funcționează fără cheie API și fără date de la utilizatori.
