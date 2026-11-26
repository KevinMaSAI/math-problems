# Research continuation log (2026-11-26 UTC)

- Original request at 01:04:18 UTC; request to continue at 01:29:16 UTC.
- Replaced the non-effective local Gaussian remainder by an explicit one, pairing u and −u and using mixed moments. Geometry with only the first and fourth losses initially forced j≥40000, tightened radial bounds gave j≥1600, all four losses gave j≥153, and case-sensitive curvature gave j≥31 for n≥3000. The earlier, weaker bounds are retained in explicit_bulk_bounds.md. They are not needed where stronger estimates apply.
- Quantified the left signs with a radius shift and a real normalization canceling the first-order center error at both good saddle groups. The unshifted cutoff 10000 works under a separate bound; shifted 6000 passes with ratio ceiling .989, but shifted 5000 and 3000 fail those same crude error bounds (this is not counterevidence).
- The remaining finite intervals were addressed by exact matching convolutions and the falling-factorial basis. Using only early signs and the analytic estimate for the rest avoids computing large-degree roots. Sharpened the compact and far-tail bounds to cover j≥39 from n=384 onward.
- Small-n exact signs n=0..384 took about 76.44 seconds, of which exact coefficient generation took 39.97 seconds. Independent first-30 check n=3000..5999 took 180.728 seconds. The first-38 run progress is captured in finite_first38_coverage_transcript.txt. At the delivery snapshot it had more than the required finite coverage. Independent direct count spot checks and arithmetic enclosure replays are included.
- Coverage was already complete at 01:52:43 UTC, about 48 minutes 25 seconds after the original request: the first-38 run had reached 3384, overlapping the completed first-30 run. A longer first-38 overlap run was left to continue, but the replay only needs it through 2999.
- Tool, billed token, and aggregate CPU usage were not provided. No public release, payment or third-party contact was made.

