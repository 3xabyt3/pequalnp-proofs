import Std.Tactic.BVDecide.LRAT.Checker
open Std.Sat Std.Tactic.BVDecide.LRAT

-- x0 and ¬x0: trivially UNSAT; LRAT: empty clause from hints 1,2
def cnf : CNF Nat := ⟨#[CNF.Clause.ofLiterals [(0, true)], CNF.Clause.ofLiterals [(0, false)]]⟩
def pf : Array IntAction := #[.addEmpty 3 #[1, 2]]

theorem t : check pf cnf = true := by decide +kernel
#print axioms t
