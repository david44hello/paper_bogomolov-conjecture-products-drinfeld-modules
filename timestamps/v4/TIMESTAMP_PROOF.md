# Cryptographic Timestamp Proof — paper_bogomolov-conjecture-products-drinfeld-modules (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bogomolov-conjecture-products-drinfeld-modules (v4)`
- **Proof Package Generated:** `2026-12-29 19:49:10 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `b2d487ef34eb5de6cc9372401f1c8622b46316ba5a8dc411a265c433f59662f0`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-29 19:49:04 UTC** (signed by DigiCert, serial `0x24DBB83602E50F79871DEA4AC296F5C7`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-29 19:49 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `bogomolov_drinfeld_products_v4.pdf` | 618,962 | `7f08f820a2212fecec8254c65dc2624149ec759c907ef90a7cd3229bc4edd629` |
| `bogomolov_drinfeld_products_v4.tex` | 127,553 | `fd6b3862da6054021c32c004afd45e83de3fcde6745099cd5fcb57f012f60e42` |
| `bogomolov_drinfeld_products_v4_source.zip` | 35,287 | `64e8ed223f58a36f6e4d5060248994973b31d7bdaed07f6c169fa07028b6b7b7` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `b2d487ef34eb5de6cc9372401f1c8622b46316ba5a8dc411a265c433f59662f0`) at **`2026-12-29 19:49:04 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `bogomolov_drinfeld_products_v4.pdf.tsr` certifies `bogomolov_drinfeld_products_v4.pdf` (SHA-256 `7f08f820a2212fecec8254c65dc2624149ec759c907ef90a7cd3229bc4edd629`) at **`2026-12-29 19:49:04 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `b2d487ef34eb5de6cc9372401f1c8622b46316ba5a8dc411a265c433f59662f0`) — **Pending Bitcoin confirmation — submitted 2026-12-29 19:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `bogomolov_drinfeld_products_v4.pdf.ots` certifies `bogomolov_drinfeld_products_v4.pdf` (SHA-256 `7f08f820a2212fecec8254c65dc2624149ec759c907ef90a7cd3229bc4edd629`) — **Pending Bitcoin confirmation — submitted 2026-12-29 19:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25766982
- **GitHub:** https://github.com/david44hello/paper_bogomolov-conjecture-products-drinfeld-modules/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25766982`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_bogomolov-conjecture-products-drinfeld-modules/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_bogomolov-conjecture-products-drinfeld-modules`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_bogomolov-conjecture-products-drinfeld-modules (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `bogomolov_drinfeld_products_v4.pdf` and `bogomolov_drinfeld_products_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
