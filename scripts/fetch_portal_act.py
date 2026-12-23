# ABOUTME: Fetches acts from the free web service of legislatie.just.ro and keeps its answer as the raw source of one act.
# ABOUTME: Run as `python -m scripts.fetch_portal_act <act_id> --number 54 --year 2026 --document 317336 [--title words]`.

from __future__ import annotations

import argparse
import hashlib
import time
import urllib.error
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone
from pathlib import Path
from xml.sax.saxutils import escape

SERVICE = "https://legislatie.just.ro/apiws/FreeWebService.svc/SOAP"
FIELDS = "{http://schemas.datacontract.org/2004/07/FreeWebService}"
RAW = Path(__file__).resolve().parent.parent / "data/raw/related"
# The service refuses faster callers and never returns more than ten acts per page.
SECONDS_BETWEEN_CALLS = 5
PAGE_SIZE = 10


def call(action: str, body: str) -> bytes:
    envelope = f'<s:Envelope xmlns:s="http://schemas.xmlsoap.org/soap/envelope/"><s:Body>{body}</s:Body></s:Envelope>'
    headers = {"Content-Type": "text/xml; charset=utf-8", "SOAPAction": f'"http://tempuri.org/IFreeWebService/{action}"',
               "User-Agent": "law-text-client/1.0"}
    while True:
        try:
            with urllib.request.urlopen(urllib.request.Request(SERVICE, envelope.encode(), headers), timeout=120) as reply:
                return reply.read()
        except urllib.error.HTTPError as exc:
            if exc.code != 429:
                raise
            time.sleep(int(exc.headers.get("Retry-After") or 120))


def token() -> str:
    answer = ET.fromstring(call("GetToken", '<GetToken xmlns="http://tempuri.org/"/>'))
    return answer.findtext(".//{http://tempuri.org/}GetTokenResult")


def search(key: str, page: int = 0, **wanted: object) -> bytes:
    """One page of acts. `wanted` takes SearchAn, SearchNumar, SearchText and SearchTitlu."""
    names = ("NumarPagina", "RezultatePagina", "SearchAn", "SearchNumar", "SearchText", "SearchTitlu")
    values = {"NumarPagina": page, "RezultatePagina": PAGE_SIZE, **wanted}
    model = "".join(f"<a:{n}>{escape(str(values[n]))}</a:{n}>" if values.get(n) is not None else f'<a:{n} i:nil="true"/>' for n in names)
    return call("Search", '<Search xmlns="http://tempuri.org/"><SearchModel xmlns:a="http://schemas.datacontract.org/2004/07/FreeWebService" '
                f'xmlns:i="http://www.w3.org/2001/XMLSchema-instance">{model}</SearchModel><tokenKey>{escape(key)}</tokenKey></Search>')


def acts(answer: bytes) -> list[dict[str, str]]:
    return [{field.tag.removeprefix(FIELDS): field.text or "" for field in act} for act in ET.fromstring(answer).iter(f"{FIELDS}Legi")]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("act_id")
    parser.add_argument("--number", required=True)
    parser.add_argument("--year", required=True)
    parser.add_argument("--document", required=True, help="the number at the end of the portal address of the act")
    parser.add_argument("--title", help="words of the title, to keep other acts with this number out of the answer")
    args = parser.parse_args()
    key, page = token(), 0
    while True:
        time.sleep(SECONDS_BETWEEN_CALLS)
        answer = search(key, page, SearchAn=args.year, SearchNumar=args.number, SearchTitlu=args.title)
        found = acts(answer)
        if any(act["LinkHtml"].endswith(f"/{args.document}") for act in found):
            break
        if len(found) < PAGE_SIZE:
            raise SystemExit(f"The service has no act {args.number}/{args.year} with document {args.document}")
        page += 1
    path = RAW / f"{args.act_id}.xml"
    path.write_bytes(answer)
    print(f'"source_url": "https://legislatie.just.ro/Public/DetaliiDocument/{args.document}",')
    print(f'"raw_path": "{path.relative_to(RAW.parents[2])}",\n"raw_sha256": "{hashlib.sha256(answer).hexdigest()}",')
    print(f'"fetched_at_utc": "{datetime.now(timezone.utc).isoformat(timespec="seconds")}"\n{len(found)} act(s) in the answer')


if __name__ == "__main__":
    main()
