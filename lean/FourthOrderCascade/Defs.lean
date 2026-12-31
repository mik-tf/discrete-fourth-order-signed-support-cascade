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

lemma bendingEnergy_nonneg (N : ℕ) (u : ℕ → ℝ) : 0 ≤ bendingEnergy N u := by
  unfold bendingEnergy
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma revEnergy_nonneg (N : ℕ) (v : ℕ → ℝ) : 0 ≤ revEnergy N v := by
  unfold revEnergy
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma l1Norm_nonneg (N : ℕ) (u : ℕ → ℝ) : 0 ≤ l1Norm N u := by
  unfold l1Norm
  exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma linfNorm_nonneg (N : ℕ) (u : ℕ → ℝ) : 0 ≤ linfNorm N u := by
  unfold linfNorm
  obtain ⟨k, hk⟩ := Finset.nonempty_Icc.mpr (Nat.zero_le N)
  exact le_trans (abs_nonneg (u k)) (Finset.le_sup' (fun k => |u k|) hk)

lemma abs_le_linfNorm {N : ℕ} {u : ℕ → ℝ} {k : ℕ} (hk : k ∈ Finset.Icc 0 N) :
    |u k| ≤ linfNorm N u := by
  unfold linfNorm
  exact Finset.le_sup' (fun k => |u k|) hk

lemma exists_mem_eq_linfNorm (N : ℕ) (u : ℕ → ℝ) :
    ∃ m ∈ Finset.Icc 0 N, |u m| = linfNorm N u := by
  unfold linfNorm
  obtain ⟨m, hm, heq⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr (Nat.zero_le N)) (fun k => |u k|)
  exact ⟨m, hm, heq.symm⟩

end FourthOrderCascade
