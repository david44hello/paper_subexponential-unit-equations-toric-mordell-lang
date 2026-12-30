# Cryptographic Timestamp Proof — paper_subexponential-unit-equations-toric-mordell-lang (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_subexponential-unit-equations-toric-mordell-lang (v3)`
- **Proof Package Generated:** `2026-12-30 22:19:03 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `19cf6268b08ba3211dddf697171abceb51f1cc978a049c0e90ea7c723abcca49`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-30 22:18:57 UTC** (signed by DigiCert, serial `0xF84A749BE9152B66C417D2CBE42FCBAB`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-30 22:18 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `subexponential_unit_equations_v3.pdf` | 1,078,637 | `9238219beebb77ef73a0a9062ddc91641bee9025a7910b100fdd501ad2a2dcf6` |
| `subexponential_unit_equations_v3.tex` | 159,088 | `cd1c9eea1e85936b1ad16ccd7695e5eadad9409df455ad042bab0c9df211d543` |
| `subexponential_unit_equations_v3_source.zip` | 46,674 | `2c11e55b866d12a572fbb7c621c1b0421e93d86ca3ca85974769a79cc18adb89` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `19cf6268b08ba3211dddf697171abceb51f1cc978a049c0e90ea7c723abcca49`) at **`2026-12-30 22:18:57 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `subexponential_unit_equations_v3.pdf.tsr` certifies `subexponential_unit_equations_v3.pdf` (SHA-256 `9238219beebb77ef73a0a9062ddc91641bee9025a7910b100fdd501ad2a2dcf6`) at **`2026-12-30 22:18:57 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `19cf6268b08ba3211dddf697171abceb51f1cc978a049c0e90ea7c723abcca49`) — **Pending Bitcoin confirmation — submitted 2026-12-30 22:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `subexponential_unit_equations_v3.pdf.ots` certifies `subexponential_unit_equations_v3.pdf` (SHA-256 `9238219beebb77ef73a0a9062ddc91641bee9025a7910b100fdd501ad2a2dcf6`) — **Pending Bitcoin confirmation — submitted 2026-12-30 22:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25811316
- **GitHub:** https://github.com/david44hello/paper_subexponential-unit-equations-toric-mordell-lang/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25811316`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_subexponential-unit-equations-toric-mordell-lang/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_subexponential-unit-equations-toric-mordell-lang`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_subexponential-unit-equations-toric-mordell-lang (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `subexponential_unit_equations_v3.pdf` and `subexponential_unit_equations_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
