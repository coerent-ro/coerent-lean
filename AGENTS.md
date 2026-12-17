# Coerent

Keep public copy and user-facing data available in English and Romanian. Write Romanian with diacritics (ă, â, î, ș, ț). Before publishing new or regenerated content, supply and review the Romanian translation alongside the English version, including examples, findings, catalog entries, graph and law headings, proof summaries, form labels and MCP guides. Add translations to the maintained source or generator so that rebuilding preserves them. Check for missing translations in the generator or its tests.

Preserve canonical identifiers, Lean source, original statutory quotations, citations, digests, dates, numeric precision and user messages. Keep translated headings and explanations separate from source evidence. Never call a hosted model from the public data API or MCP to produce a translation.

Run `lake build RoFiscal` from lean-poc and `python -m scripts.build_rule_catalog --check` from the root after a rule change. Keep the public model inputs self-contained. Keep provider instructions, user data, site code and deployments in the private repository.
