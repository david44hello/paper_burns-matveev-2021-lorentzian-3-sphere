# Cryptographic Timestamp Proof — paper_burns-matveev-2021-lorentzian-3-sphere (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_burns-matveev-2021-lorentzian-3-sphere (v3)`
- **Proof Package Generated:** `2026-12-23 14:30:49 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `c39c64063c777633617a22eab4c85b46fc94a96c9a5e83ebe057c1460409dcd9`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 14:30:48 UTC** (signed by DigiCert, serial `0x896A92DFDF51600DD9A1E076500F0304`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 14:30 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_burns_matveev_2021_lorentzian_3_sphere_problem_negative_answer_v3.pdf` | 650,735 | `8d6ae4be20607542f8a602674c533fcfc13362c49e6ca251626b31b43bcba0eb` |
| `Goel_burns_matveev_2021_lorentzian_3_sphere_problem_negative_answer_v3.tex` | 109,205 | `390467750f9b4b2db96504818d7c8a219ac854b037f8a4b120fe706a28779eff` |
| `Goel_burns_matveev_2021_lorentzian_3_sphere_problem_negative_answer_v3_source.zip` | 49,676 | `48d783bb4e29114d28c3a3b7e84da60286feeeb125c2636bf788520d1b2eba89` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `c39c64063c777633617a22eab4c85b46fc94a96c9a5e83ebe057c1460409dcd9`) at **`2026-12-23 14:30:48 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_burns_matveev_2021_lorentzian_3_sphere_problem_negative_answer_v3.pdf.tsr` certifies `Goel_burns_matveev_2021_lorentzian_3_sphere_problem_negative_answer_v3.pdf` (SHA-256 `8d6ae4be20607542f8a602674c533fcfc13362c49e6ca251626b31b43bcba0eb`) at **`2026-12-23 14:30:48 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `c39c64063c777633617a22eab4c85b46fc94a96c9a5e83ebe057c1460409dcd9`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_burns_matveev_2021_lorentzian_3_sphere_problem_negative_answer_v3.pdf.ots` certifies `Goel_burns_matveev_2021_lorentzian_3_sphere_problem_negative_answer_v3.pdf` (SHA-256 `8d6ae4be20607542f8a602674c533fcfc13362c49e6ca251626b31b43bcba0eb`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25568115
- **GitHub:** https://github.com/david44hello/paper_burns-matveev-2021-lorentzian-3-sphere/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25568115`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_burns-matveev-2021-lorentzian-3-sphere/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_burns-matveev-2021-lorentzian-3-sphere`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_burns_matveev_2021_lorentzian_3_sphere_problem_negative_answer_v3.pdf` and `Goel_burns_matveev_2021_lorentzian_3_sphere_problem_negative_answer_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
