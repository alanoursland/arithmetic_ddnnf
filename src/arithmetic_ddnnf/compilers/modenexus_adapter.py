"""ModeNexus compiler adapter with cooperative budgets and telemetry capture."""

from __future__ import annotations

import time
import tracemalloc
from dataclasses import dataclass
from typing import Optional, Sequence, Union

from modenexus import (
    CNF,
    Circuit,
    CompilationBudgetExceeded,
    CompilationCancelled,
    CompilationStats,
    CompileControl,
    compile_cnf,
)
from modenexus.fd import FDCircuit, FDCnf, compile_fd


@dataclass(frozen=True)
class CompileResult:
    """Structured outcome of a single compilation attempt."""

    status: str  # "ok", "budget_exceeded", "cancelled"
    circuit: Optional[Union[Circuit, FDCircuit]]
    stats: Optional[CompilationStats]
    elapsed_seconds: float
    peak_memory_bytes: Optional[int]
    node_count: Optional[int]
    edge_count: Optional[int]
    and_count: Optional[int]
    or_count: Optional[int]
    lit_count: Optional[int]
    error_message: Optional[str] = None


def compile_boolean_cnf(
    cnf: CNF,
    *,
    heuristic: str = "dynamic",
    var_order: Optional[Sequence[int]] = None,
    smooth: bool = True,
    timeout_seconds: Optional[float] = None,
    max_nodes: Optional[int] = None,
    max_cache_entries: Optional[int] = None,
    measure_memory: bool = False,
) -> CompileResult:
    """Compile a Boolean ``CNF`` with ModeNexus under explicit resource budgets.

    Budget overruns are captured as structured ``CompileResult`` records with
    ``status="budget_exceeded"`` rather than discarded.
    """
    last_stats: list[CompilationStats] = []

    def _on_progress(s: CompilationStats) -> None:
        last_stats.append(s)

    control = CompileControl(
        timeout_seconds=timeout_seconds,
        max_nodes=max_nodes,
        max_cache_entries=max_cache_entries,
        progress=_on_progress,
        progress_interval=60.0,  # avoid noisy mid-run snapshots; final always fires
    )

    peak_mem: Optional[int] = None
    if measure_memory:
        tracemalloc.start()

    t0 = time.perf_counter()
    try:
        circuit = compile_cnf(
            cnf,
            var_order=var_order,
            smooth=smooth,
            heuristic=heuristic,
            control=control,
        )
        elapsed = time.perf_counter() - t0
        if measure_memory:
            _, peak_mem = tracemalloc.get_traced_memory()
            tracemalloc.stop()
        cstats = circuit.stats()
        return CompileResult(
            status="ok",
            circuit=circuit,
            stats=last_stats[-1] if last_stats else None,
            elapsed_seconds=elapsed,
            peak_memory_bytes=peak_mem,
            node_count=cstats["nodes"],
            edge_count=cstats["edges"],
            and_count=cstats["and"],
            or_count=cstats["or"],
            lit_count=cstats["lit"],
        )
    except CompilationBudgetExceeded as exc:
        elapsed = time.perf_counter() - t0
        if measure_memory:
            _, peak_mem = tracemalloc.get_traced_memory()
            tracemalloc.stop()
        return CompileResult(
            status="budget_exceeded",
            circuit=None,
            stats=exc.stats,
            elapsed_seconds=elapsed,
            peak_memory_bytes=peak_mem,
            node_count=exc.stats.nodes,
            edge_count=None,
            and_count=None,
            or_count=None,
            lit_count=None,
            error_message=str(exc),
        )
    except CompilationCancelled as exc:
        elapsed = time.perf_counter() - t0
        if measure_memory:
            _, peak_mem = tracemalloc.get_traced_memory()
            tracemalloc.stop()
        return CompileResult(
            status="cancelled",
            circuit=None,
            stats=exc.stats,
            elapsed_seconds=elapsed,
            peak_memory_bytes=peak_mem,
            node_count=exc.stats.nodes,
            edge_count=None,
            and_count=None,
            or_count=None,
            lit_count=None,
            error_message=str(exc),
        )
    except Exception:
        if measure_memory and tracemalloc.is_tracing():
            tracemalloc.stop()
        raise


def compile_fd_cnf(
    cnf: FDCnf,
    *,
    heuristic: str = "dynamic",
    var_order: Optional[Sequence[int]] = None,
    smooth: bool = True,
    timeout_seconds: Optional[float] = None,
    max_nodes: Optional[int] = None,
    max_cache_entries: Optional[int] = None,
    measure_memory: bool = False,
) -> CompileResult:
    """Compile a native ``FDCnf`` with ModeNexus ``compile_fd`` under budgets."""
    last_stats: list[CompilationStats] = []

    def _on_progress(s: CompilationStats) -> None:
        last_stats.append(s)

    control = CompileControl(
        timeout_seconds=timeout_seconds,
        max_nodes=max_nodes,
        max_cache_entries=max_cache_entries,
        progress=_on_progress,
        progress_interval=60.0,
    )

    peak_mem: Optional[int] = None
    if measure_memory:
        tracemalloc.start()

    t0 = time.perf_counter()
    try:
        circuit = compile_fd(
            cnf,
            var_order=var_order,
            smooth=smooth,
            heuristic=heuristic,
            control=control,
        )
        elapsed = time.perf_counter() - t0
        if measure_memory:
            _, peak_mem = tracemalloc.get_traced_memory()
            tracemalloc.stop()
        cstats = circuit.stats()
        return CompileResult(
            status="ok",
            circuit=circuit,
            stats=last_stats[-1] if last_stats else None,
            elapsed_seconds=elapsed,
            peak_memory_bytes=peak_mem,
            node_count=cstats["nodes"],
            edge_count=cstats["edges"],
            and_count=cstats["and"],
            or_count=cstats["or"],
            lit_count=cstats["lit"],
        )
    except CompilationBudgetExceeded as exc:
        elapsed = time.perf_counter() - t0
        if measure_memory:
            _, peak_mem = tracemalloc.get_traced_memory()
            tracemalloc.stop()
        return CompileResult(
            status="budget_exceeded",
            circuit=None,
            stats=exc.stats,
            elapsed_seconds=elapsed,
            peak_memory_bytes=peak_mem,
            node_count=exc.stats.nodes,
            edge_count=None,
            and_count=None,
            or_count=None,
            lit_count=None,
            error_message=str(exc),
        )
    except CompilationCancelled as exc:
        elapsed = time.perf_counter() - t0
        if measure_memory:
            _, peak_mem = tracemalloc.get_traced_memory()
            tracemalloc.stop()
        return CompileResult(
            status="cancelled",
            circuit=None,
            stats=exc.stats,
            elapsed_seconds=elapsed,
            peak_memory_bytes=peak_mem,
            node_count=exc.stats.nodes,
            edge_count=None,
            and_count=None,
            or_count=None,
            lit_count=None,
            error_message=str(exc),
        )
    except Exception:
        if measure_memory and tracemalloc.is_tracing():
            tracemalloc.stop()
        raise
