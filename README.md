# arithmetic-ddnnf

**Arithmetic Knowledge Compilation, Exact Counting, and Representational Complexity**

`arithmetic-ddnnf` is an exploratory mathematical and computational research repository studying the knowledge-compilation complexity of integer arithmetic—primarily integer multiplication ($XY = Z$) and factorization—compiled into deterministic decomposable negation normal form (d-DNNF).

This is a standalone companion research project built on top of [ModeNexus](https://github.com/alanoursland/modenexus) ([PyPI](https://pypi.org/project/modenexus/)).

## Research Themes

- **Representational Complexity & Lower Bounds:** Formalizing and verifying an unconditional exponential lower bound on arbitrary DNNF representations of the universal integer multiplication relation $M_n(X, Y, Z) \iff XY = Z$, and contrasting *constructing a reusable representation* with *computing an exact model count*.
- **Compilation Regimes:** Separating **universal compilation** ($XY = Z$), **instance-specific compilation** ($XY = a$), and **partially conditioned compilation** (a subset of output bits fixed).
- **Arithmetic Encodings & Exact Counting:** Comparing addition (control case) and multiplication across interchangeable Boolean and finite-domain encodings (schoolbook, ripple-carry, carry-save/Wallace-tree, block-based, modular, and tensor-network encodings) with parsimonious exact-counting validation.
- **Bounded Divisor Counting & Hybrid Propagation:** Connecting interval and binary-prefix divisor counting to compiled circuits, and investigating two-sided propagation combining LSB modular constraints ($Y \equiv a X^{-1} \pmod{2^k}$) with MSB geometric interval bounds ($l \le X \le r$).

See [notes/research_plan.md](notes/research_plan.md) for the full research plan, literature context, experimental methodology, and milestones.

## Environment Setup

This project uses a standard Python virtual environment (`.venv`, ignored by Git) and Python 3.11+.

### 1. Create the virtual environment

**Windows (PowerShell):**

```powershell
python -m venv .venv
```

If you are using an Anaconda installation (for example, `C:\Users\alano\anaconda3\python.exe`):

```powershell
C:\Users\alano\anaconda3\python.exe -m venv .venv
```

**macOS / Linux:**

```bash
python3 -m venv .venv
```

### 2. Activate the virtual environment

**Windows (PowerShell):**

```powershell
.\.venv\Scripts\Activate.ps1
```

**Windows (Command Prompt):**

```cmd
.venv\Scripts\activate.bat
```

**macOS / Linux:**

```bash
source .venv/bin/activate
```

### 3. Install dependencies

With `.venv` activated:

```bash
python -m pip install --upgrade pip
pip install modenexus
```

Or without activating (Windows PowerShell):

```powershell
.venv\Scripts\python.exe -m pip install modenexus
```

### 4. Verify the installation

```bash
python -c "import modenexus; print(modenexus.__file__)"
```

## Planned Repository Layout

As the project progresses through the milestones in [notes/research_plan.md](notes/research_plan.md), the repository will follow this structure:

```text
arithmetic-ddnnf/
├── README.md
├── pyproject.toml
├── src/arithmetic_ddnnf/
│   ├── encodings/      # Interchangeable Boolean & finite-domain arithmetic encoders
│   ├── compilers/      # ModeNexus & external compiler wrappers
│   ├── counting/       # Exact counting & brute-force validation utilities
│   ├── geometry/       # Bounded divisor counting & interval exclusion
│   ├── propagation/    # Hybrid modular / geometric propagators
│   ├── instances/      # Reproducible benchmark instance generators
│   └── benchmarks/     # Scaling & profiling harnesses
├── tests/              # Correctness & parsimony test suites
├── theory/             # Formal proofs and complexity notes
├── docs/               # Literature review & experimental methodology
├── experiments/        # Reproducible experiment scripts
├── results/            # Recorded benchmark outputs
└── notes/              # Working research notes
```
