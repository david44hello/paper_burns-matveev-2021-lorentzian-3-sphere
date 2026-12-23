# Cryptographic Timestamp Proof — paper_burns-matveev-2021-lorentzian-3-sphere (expanded-v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_burns-matveev-2021-lorentzian-3-sphere (expanded-v3)`
- **Proof Package Generated:** `2026-12-23 14:31:35 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `91fa42b0e5f21e4d1f7e185a46ef8bc3175a862e3f061f8f6bdb51d5c699d994`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 14:31:32 UTC** (signed by DigiCert, serial `0xF74E2A64F73F647B09C552262F2BC100`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981317 at 2026-12-23 15:06:02 UTC** (block hash `00000000000000000000f6f691593b5877f0e4f1554dcc3bc6882e725949902d`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_expanded_version_burns_matveev_2021_lorentzian_3_sphere_problem_negative_answer_v3.pdf` | 717,439 | `f5b37e5a5d114a929649a7dff44f9a6413006e87eb32c9bdf135a04a6e922636` |
| `Goel_expanded_version_burns_matveev_2021_lorentzian_3_sphere_problem_negative_answer_v3.tex` | 131,689 | `529c94b1b10bab7ccd16fc5d8e77c44e621e35a5b9326933d0a28598699c9bd0` |
| `Goel_expanded_version_burns_matveev_2021_lorentzian_3_sphere_problem_negative_answer_v3_source.zip` | 57,315 | `0471f81edde61a5953d7f5a2d38f282b0d30bbb69f3eea9553ea3d78aa2dc14d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `91fa42b0e5f21e4d1f7e185a46ef8bc3175a862e3f061f8f6bdb51d5c699d994`) at **`2026-12-23 14:31:32 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_expanded_version_burns_matveev_2021_lorentzian_3_sphere_problem_negative_answer_v3.pdf.tsr` certifies `Goel_expanded_version_burns_matveev_2021_lorentzian_3_sphere_problem_negative_answer_v3.pdf` (SHA-256 `f5b37e5a5d114a929649a7dff44f9a6413006e87eb32c9bdf135a04a6e922636`) at **`2026-12-23 14:31:32 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `91fa42b0e5f21e4d1f7e185a46ef8bc3175a862e3f061f8f6bdb51d5c699d994`) — **Confirmed in Bitcoin block #981317 at `2026-12-23 15:06:02 UTC`** (block `00000000000000000000f6f691593b5877f0e4f1554dcc3bc6882e725949902d`).
- **OpenTimestamps (`.ots`):** `Goel_expanded_version_burns_matveev_2021_lorentzian_3_sphere_problem_negative_answer_v3.pdf.ots` certifies `Goel_expanded_version_burns_matveev_2021_lorentzian_3_sphere_problem_negative_answer_v3.pdf` (SHA-256 `f5b37e5a5d114a929649a7dff44f9a6413006e87eb32c9bdf135a04a6e922636`) — **Confirmed in Bitcoin block #981317 at `2026-12-23 15:06:02 UTC`** (block `00000000000000000000f6f691593b5877f0e4f1554dcc3bc6882e725949902d`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25568117
- **GitHub:** https://github.com/david44hello/paper_burns-matveev-2021-lorentzian-3-sphere/tree/expanded-v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25568117`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_burns-matveev-2021-lorentzian-3-sphere/tree/expanded-v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_burns-matveev-2021-lorentzian-3-sphere`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_expanded_version_burns_matveev_2021_lorentzian_3_sphere_problem_negative_answer_v3.pdf` and `Goel_expanded_version_burns_matveev_2021_lorentzian_3_sphere_problem_negative_answer_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
