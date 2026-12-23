# Cryptographic Timestamp Proof — paper_bogomolov-conjecture-products-drinfeld-modules (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bogomolov-conjecture-products-drinfeld-modules (v3)`
- **Proof Package Generated:** `2026-12-23 02:21:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `ce7dd1137ba57808554897cddec125f1b457d9bed01246331247b9bd8220fce1`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:21:24 UTC** (signed by DigiCert, serial `0x231BC8A790EC35DA51A75A46BE2DFACF`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:21 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `bogomolov_drinfeld_products_v3.pdf` | 635,292 | `82572882fc4b7458617709d2363fe1e8ede9cc85d381d7de12a8e2815b0353b1` |
| `bogomolov_drinfeld_products_v3_source.zip` | 34,278 | `c69c12f2034c25f032c41f9210bd18ec15beaaf07ce98c5091f99d6429d9ead2` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `ce7dd1137ba57808554897cddec125f1b457d9bed01246331247b9bd8220fce1`) at **`2026-12-23 02:21:24 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `bogomolov_drinfeld_products_v3.pdf.tsr` certifies `bogomolov_drinfeld_products_v3.pdf` (SHA-256 `82572882fc4b7458617709d2363fe1e8ede9cc85d381d7de12a8e2815b0353b1`) at **`2026-12-23 02:21:24 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `ce7dd1137ba57808554897cddec125f1b457d9bed01246331247b9bd8220fce1`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:21 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `bogomolov_drinfeld_products_v3.pdf.ots` certifies `bogomolov_drinfeld_products_v3.pdf` (SHA-256 `82572882fc4b7458617709d2363fe1e8ede9cc85d381d7de12a8e2815b0353b1`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:21 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25453247
- **GitHub:** https://github.com/david44hello/paper_bogomolov-conjecture-products-drinfeld-modules/releases/tag/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25453247`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_bogomolov-conjecture-products-drinfeld-modules/releases/tag/v3`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_bogomolov-conjecture-products-drinfeld-modules`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `bogomolov_drinfeld_products_v3.pdf` and `bogomolov_drinfeld_products_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
