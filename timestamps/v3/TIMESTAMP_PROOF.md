# Cryptographic Timestamp Proof — paper_grothendieck-andre-period-conjecture-abelian (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_grothendieck-andre-period-conjecture-abelian (v3)`
- **Proof Package Generated:** `2026-12-23 13:18:00 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e20840912aeb2908fd98710eef4e1b16d38e001798e4b0f0553d1a7d328bd28c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 13:17:58 UTC** (signed by DigiCert, serial `0x8B88C79C4BEC328EF64993CEF8487BCA`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 13:18 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Grothendieck_Andre_Generalized_Period_Conjecture_Abelian_Varieties_v3.pdf` | 1,023,295 | `8f540b4ae0e3033e43613a91c7976b25a9d6bb6490185760c803fdd928a63d34` |
| `Grothendieck_Andre_Generalized_Period_Conjecture_Abelian_Varieties_v3_source.zip` | 56,021 | `60228cfbeab71438d0bf846db818e7f1f31790e42be9c04ece48a53e1282f33e` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e20840912aeb2908fd98710eef4e1b16d38e001798e4b0f0553d1a7d328bd28c`) at **`2026-12-23 13:17:58 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Grothendieck_Andre_Generalized_Period_Conjecture_Abelian_Varieties_v3.pdf.tsr` certifies `Grothendieck_Andre_Generalized_Period_Conjecture_Abelian_Varieties_v3.pdf` (SHA-256 `8f540b4ae0e3033e43613a91c7976b25a9d6bb6490185760c803fdd928a63d34`) at **`2026-12-23 13:17:58 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e20840912aeb2908fd98710eef4e1b16d38e001798e4b0f0553d1a7d328bd28c`) — **Pending Bitcoin confirmation — submitted 2026-12-23 13:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Grothendieck_Andre_Generalized_Period_Conjecture_Abelian_Varieties_v3.pdf.ots` certifies `Grothendieck_Andre_Generalized_Period_Conjecture_Abelian_Varieties_v3.pdf` (SHA-256 `8f540b4ae0e3033e43613a91c7976b25a9d6bb6490185760c803fdd928a63d34`) — **Pending Bitcoin confirmation — submitted 2026-12-23 13:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25567065
- **GitHub:** https://github.com/david44hello/paper_grothendieck-andre-period-conjecture-abelian/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25567065`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_grothendieck-andre-period-conjecture-abelian/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_grothendieck-andre-period-conjecture-abelian`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Grothendieck_Andre_Generalized_Period_Conjecture_Abelian_Varieties_v3.pdf` and `Grothendieck_Andre_Generalized_Period_Conjecture_Abelian_Varieties_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
