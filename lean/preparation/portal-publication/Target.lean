import Mathlib.Data.Set.Function
import Mathlib.Data.List.Infix

/-- Words on the doubled alphabet avoiding the two nesting patterns and 132 and 213. -/
def nonnesting132213Words (n : ℕ) : Set (List ℕ) :=
  {w |
    w.Perm ((List.range' 1 n).flatMap fun i => [i, i]) ∧
    (∀ a b : ℕ, a ≠ b → ¬ ([a, b, b, a].Sublist w)) ∧
    (∀ a b c : ℕ, a < b → b < c →
      ¬ ([a, c, b].Sublist w) ∧ ¬ ([b, a, c].Sublist w))}

/-- Mark the right endpoint of each domino in a tiling by squares and dominoes. -/
def fibonacciEndpointWords (n : ℕ) : Set (List Bool) :=
  {w | w.length = n ∧ w.head? ≠ some true ∧ ¬ ([true, true].IsInfix w)}

/-- Record the gaps before and between the copies of m after deleting all larger letters.
Use the two gap bits in their original order for even m and swap them for odd m. -/
def nonnestingFibonacciStep (w : List ℕ) (m : ℕ) : Bool × Bool :=
  let restricted := w.filter fun i => i ≤ m
  let before := restricted.head? != some m
  let between := (restricted.dropWhile (· != m))[1]? != some m
  if m % 2 = 0 then (before, between) else (between, before)

/-- Read the two endpoint tracks in order of increasing letter. -/
def nonnestingFibonacciMap (n : ℕ) (w : List ℕ) : List Bool × List Bool :=
  ((List.range' 1 n).map (nonnestingFibonacciStep w)).unzip

/-- The specified gap map gives the direct bijection asked for in Further research. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    Set.BijOn (nonnestingFibonacciMap n)
      (nonnesting132213Words n)
      (fibonacciEndpointWords n ×ˢ fibonacciEndpointWords n)
