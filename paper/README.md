# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact and high-precision computations for Mandel-Robins bounding error, exactness, and topology of real palindromic and trimmed gcd polynomials (Problems 1, 2, 4, 8, and 10). | Sections 5, 6 | 2 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte, but for the lines shown below.
They need Python 3 and no other package.

`numbers.json` is the file recorded for the paper. A new run gives 13 of its lines with other last digits, because another machine rounds differently; the paper prints none of these numbers in full:

    line 2246, recorded:        "raw": "0.0018620064973855536",
    line 2246, new run:         "raw": "0.0018620064973855566",
    line 2255, recorded:        "raw": "0.0033085473828192284",
    line 2255, new run:         "raw": "0.003308547382819249",
    line 2264, recorded:        "raw": "0.0018898177122295245",
    line 2264, new run:         "raw": "0.0018898177122294716",
    line 2273, recorded:        "raw": "0.00946891247450222",
    line 2273, new run:         "raw": "0.009468912474502217",
    line 2291, recorded:        "raw": "0.0020806131954227",
    line 2291, new run:         "raw": "0.0020806131954227047",
    line 2300, recorded:        "raw": "0.0018496791880796063",
    line 2300, new run:         "raw": "0.0018496791880796028",
    line 2309, recorded:        "raw": "0.0017343402675217036",
    line 2309, new run:         "raw": "0.0017343402675217047",
    line 2318, recorded:        "raw": "0.0017367330715253773",
    line 2318, new run:         "raw": "0.0017367330715253846",
    line 2327, recorded:        "raw": "0.001777689282885109",
    line 2327, new run:         "raw": "0.0017776892828851314",
    line 2336, recorded:        "raw": "0.5000000000000002",
    line 2336, new run:         "raw": "0.5000000000000003",
    line 2453, recorded:        "raw": "2.179724945656718",
    line 2453, new run:         "raw": "2.179724945656671",
    line 2462, recorded:        "raw": "2.1279676132547505",
    line 2462, new run:         "raw": "2.1279676132547447",
    line 2471, recorded:        "raw": "2.1667993839240105",
    line 2471, new run:         "raw": "2.1667993839239856",

These files belong to the edition 2026-12-21-v8 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `37bcd0c2d931a19699fc98704397f79c2059e2b34ad7e5c08c379bc276e49627`; of this copy: `7ed7c3991d88a8fdd15c335869b90c2cf86575b8215df96334c97b34392b1e1c`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
