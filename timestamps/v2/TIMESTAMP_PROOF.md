# Cryptographic Timestamp Proof — paper_geometric-morton-silverman-rational-maps (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_geometric-morton-silverman-rational-maps (v2)`
- **Proof Package Generated:** `2026-12-23 15:04:19 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `2ced871fc05ddac9b2e0a800c388fbe8041c551a212a79d1333931b66f5b51c1`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 15:04:18 UTC** (signed by DigiCert, serial `0x112DB23A3A6046ECA046C807758CEB52`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 15:04 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `geometric_morton_silverman_rational_maps_v2_frozen.pdf` | 533,920 | `f595d3115348212d33535c86893f82c66c9321db8d5153ce3a7c1336001bd872` |
| `geometric_morton_silverman_rational_maps_v2_source.zip` | 17,308 | `c9d195068809dccb2331170fbbfe9ea7886eec9b6ee21accd29330f48a2755fa` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `2ced871fc05ddac9b2e0a800c388fbe8041c551a212a79d1333931b66f5b51c1`) at **`2026-12-23 15:04:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `geometric_morton_silverman_rational_maps_v2_frozen.pdf.tsr` certifies `geometric_morton_silverman_rational_maps_v2_frozen.pdf` (SHA-256 `f595d3115348212d33535c86893f82c66c9321db8d5153ce3a7c1336001bd872`) at **`2026-12-23 15:04:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `2ced871fc05ddac9b2e0a800c388fbe8041c551a212a79d1333931b66f5b51c1`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:04 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `geometric_morton_silverman_rational_maps_v2_frozen.pdf.ots` certifies `geometric_morton_silverman_rational_maps_v2_frozen.pdf` (SHA-256 `f595d3115348212d33535c86893f82c66c9321db8d5153ce3a7c1336001bd872`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:04 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25569170
- **GitHub:** https://github.com/david44hello/paper_geometric-morton-silverman-rational-maps/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25569170`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_geometric-morton-silverman-rational-maps/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_geometric-morton-silverman-rational-maps`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_geometric-morton-silverman-rational-maps (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `geometric_morton_silverman_rational_maps_v2_frozen.pdf` and `geometric_morton_silverman_rational_maps_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
