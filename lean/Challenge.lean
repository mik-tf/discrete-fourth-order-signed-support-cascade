import Mathlib

namespace FourthOrderCascade

noncomputable def bendingEnergy (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (N - 1), (u (k + 1) - 2 * u k + u (k - 1)) ^ 2

noncomputable def l1Norm (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 0 N, |u k|

noncomputable def linfNorm (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  (Finset.Icc 0 N).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le N)) (fun k => |u k|)

noncomputable def revEnergy (N : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 0 (N - 2), (v j - 2 * v (j + 1) + v (j + 2)) ^ 2

def revDiff2 (v : ℕ → ℝ) (j : ℕ) : ℝ :=
  v j - 2 * v (j + 1) + v (j + 2)

def revGrad (v : ℕ → ℝ) (j : ℕ) : ℝ :=
  2 * (revDiff2 v j
    - (if 1 ≤ j then 2 * revDiff2 v (j - 1) else 0)
    + (if 2 ≤ j then revDiff2 v (j - 2) else 0))

def evalVec5 (x y z w : ℝ) (j : ℕ) : ℝ :=
  match j with
  | 0 => 1
  | 1 => x
  | 2 => y
  | 3 => z
  | 4 => w
  | _ => 0

noncomputable def branchProfile (lam : ℝ) (j : ℕ) : ℝ :=
  if 4 ≤ lam then evalVec5 0 0 0 0 j
  else if 2 / 3 ≤ lam then evalVec5 ((4 - lam) / 10) 0 0 0 j
  else if 6 / 23 ≤ lam then evalVec5 ((8 - 5 * lam) / 14) ((6 - 9 * lam) / 28) 0 0 j
  else if 7 / 40 ≤ lam then
    evalVec5 ((92 - 63 * lam) / 158) ((36 - 59 * lam) / 158) 0 ((-6 + 23 * lam) / 158) j
  else if 2 / 13 ≤ lam then
    evalVec5 ((16 - 27 * lam) / 22) ((52 - 195 * lam) / 110) ((14 - 80 * lam) / 55) ((2 - 13 * lam) / 22) j
  else
    evalVec5 ((4 - 5 * lam) / 6) ((22 - 65 * lam) / 60) ((2 - 10 * lam) / 15) 0 j

noncomputable def invCFourth (lam : ℝ) : ℝ :=
  if 4 ≤ lam then lam + 1
  else if 2 / 3 ≤ lam then -(lam ^ 2 - 28 * lam - 4) / 20
  else if 6 / 23 ≤ lam then -(19 * lam ^ 2 - 100 * lam - 4) / 56
  else if 7 / 40 ≤ lam then -(145 * lam ^ 2 - 584 * lam - 20) / 316
  else if 2 / 13 ≤ lam then -(425 * lam ^ 2 - 520 * lam - 4) / 220
  else -(155 * lam ^ 2 - 260 * lam - 4) / 120

noncomputable def witnessForward (N : ℕ) (lam : ℝ) (k : ℕ) : ℝ :=
  if k ≤ N then branchProfile lam (N - k) else 0

theorem subgradient_nonneg (g lam v eta : ℝ) (hlam : 0 ≤ lam)
    (hg_bound : |g| ≤ lam) (hg_eq : g * v = -lam * |v|) :
    0 ≤ g * eta + lam * (|v + eta| - |v|) := by
  sorry

theorem bending_bregman_identity (N : ℕ) (hN : 3 ≤ N) (v eta : ℕ → ℝ)
    (h0 : eta 0 = 0) (hN1 : eta (N - 1) = 0) (hN0 : eta N = 0) :
    revEnergy N (fun j => v j + eta j) - revEnergy N v =
      revEnergy N eta + ∑ j ∈ Finset.Icc 1 (N - 2), revGrad v j * eta j := by
  sorry

theorem bending_energy_pos_of_nonzero (N : ℕ) (hN : 2 ≤ N) (eta : ℕ → ℝ)
    (h0 : eta 0 = 0) (h1 : eta 1 = 0) (hne : ∃ k ∈ Finset.Icc 0 N, eta k ≠ 0) :
    0 < bendingEnergy N eta := by
  sorry

theorem endpoint_shift_reduction (N : ℕ) (hN : 2 ≤ N) (lam : ℝ) (hlam : 0 ≤ lam)
    (u : ℕ → ℝ) (hu0 : u 0 = 0) (hu1 : u 1 = 0) (hHpos : 0 < linfNorm N u) :
    ∃ uT : ℕ → ℝ,
      uT 0 = 0 ∧
      uT 1 = 0 ∧
      uT N = 1 ∧
      (∀ k ≤ N, |uT k| ≤ 1) ∧
      bendingEnergy N uT + lam * l1Norm N uT ≤
        (bendingEnergy N u + lam * linfNorm N u * l1Norm N u) / (linfNorm N u) ^ 2 := by
  sorry

theorem six_branch_exact_kkt (N : ℕ) (hN : 6 ≤ N) (lam : ℝ) (hlam : 4 / 35 ≤ lam)
    (u : ℕ → ℝ) (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
    linfNorm N u ^ 2 * invCFourth lam ≤ bendingEnergy N u + lam * linfNorm N u * l1Norm N u := by
  sorry

theorem six_branch_attains (N : ℕ) (hN : 6 ≤ N) (lam : ℝ) (hlam : 4 / 35 ≤ lam) :
    witnessForward N lam 0 = 0 ∧
    witnessForward N lam 1 = 0 ∧
    linfNorm N (witnessForward N lam) = 1 ∧
    bendingEnergy N (witnessForward N lam) +
      lam * linfNorm N (witnessForward N lam) * l1Norm N (witnessForward N lam) =
        invCFourth lam := by
  sorry

theorem negative_island_strict (lam : ℝ) (hlo : 7 / 40 < lam) (hhi : lam < 6 / 23) :
    branchProfile lam 0 = 1 ∧
    0 < branchProfile lam 1 ∧
    0 < branchProfile lam 2 ∧
    branchProfile lam 3 = 0 ∧
    branchProfile lam 4 < 0 := by
  sorry

end FourthOrderCascade
