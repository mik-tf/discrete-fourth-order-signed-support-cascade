import FourthOrderCascade.Bregman

namespace FourthOrderCascade

private lemma evalVec5_ge_five (x y z w : ℝ) {j : ℕ} (hj : 5 ≤ j) :
    evalVec5 x y z w j = 0 := by
  rcases j with _ | _ | _ | _ | _ | k
  · omega
  · omega
  · omega
  · omega
  · omega
  · rfl

private lemma evalVec5_revDiff2_ge_five (x y z w : ℝ) {j : ℕ} (hj : 5 ≤ j) :
    revDiff2 (evalVec5 x y z w) j = 0 := by
  unfold revDiff2
  rw [evalVec5_ge_five x y z w hj,
      evalVec5_ge_five x y z w (by omega),
      evalVec5_ge_five x y z w (by omega)]
  ring

private lemma evalVec5_revGrad_eq (x y z w : ℝ) :
    revGrad (evalVec5 x y z w) 1 = 2 * (-2 + 5 * x - 4 * y + z) ∧
    revGrad (evalVec5 x y z w) 2 = 2 * (1 - 4 * x + 6 * y - 4 * z + w) ∧
    revGrad (evalVec5 x y z w) 3 = 2 * (x - 4 * y + 6 * z - 4 * w) ∧
    revGrad (evalVec5 x y z w) 4 = 2 * (y - 4 * z + 6 * w) ∧
    revGrad (evalVec5 x y z w) 5 = 2 * (z - 4 * w) ∧
    revGrad (evalVec5 x y z w) 6 = 2 * w ∧
    (∀ j, 7 ≤ j → revGrad (evalVec5 x y z w) j = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold revGrad revDiff2 evalVec5; norm_num; ring
  · unfold revGrad revDiff2 evalVec5; norm_num; ring
  · unfold revGrad revDiff2 evalVec5; norm_num; ring
  · unfold revGrad revDiff2 evalVec5; norm_num; ring
  · unfold revGrad revDiff2 evalVec5; norm_num; ring
  · unfold revGrad revDiff2 evalVec5; norm_num
  · intro j hj
    unfold revGrad
    have h1 : 1 ≤ j := by omega
    have h2 : 2 ≤ j := by omega
    simp only [h1, h2, ↓reduceIte]
    rw [evalVec5_revDiff2_ge_five x y z w (by omega),
        evalVec5_revDiff2_ge_five x y z w (by omega),
        evalVec5_revDiff2_ge_five x y z w (by omega)]
    ring

private lemma evalVec5_revEnergy (N : ℕ) (hN : 6 ≤ N) (x y z w : ℝ) :
    revEnergy N (evalVec5 x y z w) =
      (1 - 2 * x + y) ^ 2 + (x - 2 * y + z) ^ 2 +
        (y - 2 * z + w) ^ 2 + (z - 2 * w) ^ 2 + w ^ 2 := by
  unfold revEnergy
  rw [sum_Icc_split (by omega : 0 ≤ 4 + 1) (by omega : 4 ≤ N - 2)]
  have htail : ∑ j ∈ Finset.Icc 5 (N - 2),
      (evalVec5 x y z w j - 2 * evalVec5 x y z w (j + 1) + evalVec5 x y z w (j + 2)) ^ 2 = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hj5 : 5 ≤ j := (Finset.mem_Icc.mp hj).1
    have h := evalVec5_revDiff2_ge_five x y z w hj5
    unfold revDiff2 at h
    rw [h, sq, mul_zero]
  rw [htail, add_zero]
  have h04 : Finset.Icc 0 4 = {0, 1, 2, 3, 4} := by decide
  rw [h04]
  simp [evalVec5]
  ring

private lemma evalVec5_l1Norm_rev (N : ℕ) (hN : 6 ≤ N) (x y z w : ℝ) :
    l1Norm N (fun k => evalVec5 x y z w (N - k)) = 1 + |x| + |y| + |z| + |w| := by
  unfold l1Norm
  have hrev :
      ∑ k ∈ Finset.Icc 0 N, |evalVec5 x y z w (N - k)| =
        ∑ j ∈ Finset.Icc 0 N, |evalVec5 x y z w j| := by
    refine Finset.sum_bij (fun k _ => N - k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      omega
    · intro k1 hk1 k2 hk2 h
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨N - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _
      rfl
  rw [hrev, sum_Icc_split (by omega : 0 ≤ 4 + 1) (by omega : 4 ≤ N)]
  have htail : ∑ j ∈ Finset.Icc 5 N, |evalVec5 x y z w j| = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [evalVec5_ge_five x y z w (Finset.mem_Icc.mp hj).1, abs_zero]
  rw [htail, add_zero]
  have h04 : Finset.Icc 0 4 = {0, 1, 2, 3, 4} := by decide
  rw [h04]
  simp [evalVec5]
  ring

private lemma bendingEnergy_rev_cancel (N : ℕ) (hN : 2 ≤ N) (u : ℕ → ℝ) :
    bendingEnergy N u = revEnergy N (fun j => u (N - j)) := by
  rw [← bendingEnergy_eq_revEnergy N hN (fun j => u (N - j))]
  unfold bendingEnergy
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_Icc] at hk
  have hk1 : k + 1 ≤ N := by omega
  have hk0 : k ≤ N := by omega
  have hkm : k - 1 ≤ N := by omega
  dsimp only
  rw [Nat.sub_sub_self hk1, Nat.sub_sub_self hk0, Nat.sub_sub_self hkm]

private lemma l1Norm_rev_cancel (N : ℕ) (u : ℕ → ℝ) :
    l1Norm N u = ∑ j ∈ Finset.Icc 0 N, |u (N - j)| := by
  unfold l1Norm
  refine Finset.sum_bij (fun k _ => N - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
  · intro j hj; rw [Finset.mem_Icc] at hj
    refine ⟨N - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Nat.sub_sub_self hk.2]

private lemma evalVec5_global_lower_bound (N : ℕ) (hN : 6 ≤ N) (lam : ℝ) (hlam : 0 ≤ lam)
    (x y z w invC : ℝ)
    (h_cost : (1 - 2 * x + y) ^ 2 + (x - 2 * y + z) ^ 2 + (y - 2 * z + w) ^ 2 +
      (z - 2 * w) ^ 2 + w ^ 2 + lam * (1 + |x| + |y| + |z| + |w|) = invC)
    (hg1 : |2 * (-2 + 5 * x - 4 * y + z)| ≤ lam ∧ 2 * (-2 + 5 * x - 4 * y + z) * x = -lam * |x|)
    (hg2 : |2 * (1 - 4 * x + 6 * y - 4 * z + w)| ≤ lam ∧
      2 * (1 - 4 * x + 6 * y - 4 * z + w) * y = -lam * |y|)
    (hg3 : |2 * (x - 4 * y + 6 * z - 4 * w)| ≤ lam ∧
      2 * (x - 4 * y + 6 * z - 4 * w) * z = -lam * |z|)
    (hg4 : |2 * (y - 4 * z + 6 * w)| ≤ lam ∧ 2 * (y - 4 * z + 6 * w) * w = -lam * |w|)
    (hg5 : |2 * (z - 4 * w)| ≤ lam)
    (hg6 : |2 * w| ≤ lam)
    {uT : ℕ → ℝ} (hu0 : uT 0 = 0) (hu1 : uT 1 = 0) (huN : uT N = 1) :
    invC + bendingEnergy N (fun k => uT k - evalVec5 x y z w (N - k)) ≤
      bendingEnergy N uT + lam * l1Norm N uT := by
  set v := evalVec5 x y z w
  set wRev : ℕ → ℝ := fun j => uT (N - j)
  set eta : ℕ → ℝ := fun j => wRev j - v j
  have heta0 : eta 0 = 0 := by
    simp [eta, wRev, v, evalVec5, huN]
  have hetaN1 : eta (N - 1) = 0 := by
    have hsub : N - (N - 1) = 1 := by omega
    have hge5 : 5 ≤ N - 1 := by omega
    simp [eta, wRev, hsub, hu1, v, evalVec5_ge_five x y z w hge5]
  have hetaN : eta N = 0 := by
    have hge5 : 5 ≤ N := by omega
    simp [eta, wRev, hu0, v, evalVec5_ge_five x y z w hge5]
  have hwRev_eq : ∀ j, wRev j = v j + eta j := by
    intro j
    simp [eta]
  have hE_uT : bendingEnergy N uT = revEnergy N (fun j => v j + eta j) := by
    rw [bendingEnergy_rev_cancel N (by omega) uT]
    unfold revEnergy
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [eta, wRev]
    ring
  have hE_diff : bendingEnergy N (fun k => uT k - v (N - k)) = revEnergy N eta := by
    rw [bendingEnergy_rev_cancel N (by omega) (fun k => uT k - v (N - k))]
    unfold revEnergy
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj_le : j + 2 ≤ N := by
      have := (Finset.mem_Icc.mp hj).2
      omega
    have hj0 : j ≤ N := by omega
    have hj1 : j + 1 ≤ N := by omega
    simp only [eta, wRev, Nat.sub_sub_self hj0, Nat.sub_sub_self hj1, Nat.sub_sub_self hj_le]
  have hBreg := bending_bregman_identity N (by omega) v eta heta0 hetaN1 hetaN
  have hl1_uT : l1Norm N uT = ∑ j ∈ Finset.Icc 0 N, |v j + eta j| := by
    rw [l1Norm_rev_cancel N uT]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    simp only [eta, wRev]
    ring
  have hl1_v : l1Norm N (fun k => v (N - k)) = ∑ j ∈ Finset.Icc 0 N, |v j| := by
    rw [l1Norm_rev_cancel N (fun k => v (N - k))]
    unfold v
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
    rw [Nat.sub_sub_self hjN]
  have hl1_diff :
      l1Norm N uT - l1Norm N (fun k => v (N - k)) =
        ∑ j ∈ Finset.Icc 1 (N - 2), (|v j + eta j| - |v j|) := by
    rw [hl1_uT, hl1_v, ← Finset.sum_sub_distrib]
    rw [sum_Icc_split (b := 0) (by omega) (by omega)]
    have h0term : ∑ j ∈ Finset.Icc 0 0, (|v j + eta j| - |v j|) = 0 := by
      simp [heta0]
    rw [h0term, zero_add]
    rw [sum_Icc_split (b := N - 2) (by omega) (by omega)]
    have htail : ∑ j ∈ Finset.Icc (N - 1) N, (|v j + eta j| - |v j|) = 0 := by
      have h_eq : N - 2 + 1 = N - 1 := by omega
      refine Finset.sum_eq_zero (fun j hj => ?_)
      rw [Finset.mem_Icc] at hj
      have hj_or : j = N - 1 ∨ j = N := by omega
      rcases hj_or with rfl | rfl
      · simp [hetaN1]
      · simp [hetaN]
    have h_eq : N - 2 + 1 = N - 1 := by omega
    rw [h_eq, htail, add_zero]
  have hv_cost : revEnergy N v + lam * l1Norm N (fun k => v (N - k)) = invC := by
    rw [evalVec5_revEnergy N hN x y z w, evalVec5_l1Norm_rev N hN x y z w]
    exact h_cost
  have hkkt : 0 ≤ ∑ j ∈ Finset.Icc 1 (N - 2),
      (revGrad v j * eta j + lam * (|v j + eta j| - |v j|)) := by
    refine Finset.sum_nonneg (fun j hj => ?_)
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hg := evalVec5_revGrad_eq x y z w
    apply subgradient_nonneg (revGrad v j) lam (v j) (eta j) hlam
    · rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ 7 ≤ j) with
        rfl | rfl | rfl | rfl | rfl | rfl | hj7
      · rw [hg.1]; exact hg1.1
      · rw [hg.2.1]; exact hg2.1
      · rw [hg.2.2.1]; exact hg3.1
      · rw [hg.2.2.2.1]; exact hg4.1
      · rw [hg.2.2.2.2.1]; exact hg5
      · rw [hg.2.2.2.2.2.1]; exact hg6
      · rw [hg.2.2.2.2.2.2 j hj7, abs_zero]; exact hlam
    · rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ 7 ≤ j) with
        rfl | rfl | rfl | rfl | rfl | rfl | hj7
      · rw [hg.1]; exact hg1.2
      · rw [hg.2.1]; exact hg2.2
      · rw [hg.2.2.1]; exact hg3.2
      · rw [hg.2.2.2.1]; exact hg4.2
      · have hv5 : v 5 = 0 := evalVec5_ge_five x y z w (by omega)
        rw [hv5, mul_zero, abs_zero, mul_zero]
      · have hv6 : v 6 = 0 := evalVec5_ge_five x y z w (by omega)
        rw [hv6, mul_zero, abs_zero, mul_zero]
      · have hj5 : 5 ≤ j := by omega
        have hvj : v j = 0 := evalVec5_ge_five x y z w hj5
        rw [hvj, mul_zero, abs_zero, mul_zero]
  have hcombine :
      (bendingEnergy N uT + lam * l1Norm N uT) - invC =
        bendingEnergy N (fun k => uT k - v (N - k)) +
          ∑ j ∈ Finset.Icc 1 (N - 2),
            (revGrad v j * eta j + lam * (|v j + eta j| - |v j|)) := by
    rw [hE_uT, hE_diff, ← hv_cost]
    have hsum :
        ∑ j ∈ Finset.Icc 1 (N - 2), (revGrad v j * eta j + lam * (|v j + eta j| - |v j|)) =
          (∑ j ∈ Finset.Icc 1 (N - 2), revGrad v j * eta j) +
            lam * ∑ j ∈ Finset.Icc 1 (N - 2), (|v j + eta j| - |v j|) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hsum, ← hl1_diff]
    linarith [hBreg]
  linarith

private lemma branch_kkt_data (lam : ℝ) (hlam : 4 / 35 ≤ lam) :
    ∃ x y z w : ℝ,
      (∀ j, branchProfile lam j = evalVec5 x y z w j) ∧
      |x| ≤ 1 ∧ |y| ≤ 1 ∧ |z| ≤ 1 ∧ |w| ≤ 1 ∧
      (1 - 2 * x + y) ^ 2 + (x - 2 * y + z) ^ 2 + (y - 2 * z + w) ^ 2 +
        (z - 2 * w) ^ 2 + w ^ 2 + lam * (1 + |x| + |y| + |z| + |w|) = invCFourth lam ∧
      (|2 * (-2 + 5 * x - 4 * y + z)| ≤ lam ∧ 2 * (-2 + 5 * x - 4 * y + z) * x = -lam * |x|) ∧
      (|2 * (1 - 4 * x + 6 * y - 4 * z + w)| ≤ lam ∧
        2 * (1 - 4 * x + 6 * y - 4 * z + w) * y = -lam * |y|) ∧
      (|2 * (x - 4 * y + 6 * z - 4 * w)| ≤ lam ∧
        2 * (x - 4 * y + 6 * z - 4 * w) * z = -lam * |z|) ∧
      (|2 * (y - 4 * z + 6 * w)| ≤ lam ∧ 2 * (y - 4 * z + 6 * w) * w = -lam * |w|) ∧
      |2 * (z - 4 * w)| ≤ lam ∧
      |2 * w| ≤ lam := by
  by_cases h4 : 4 ≤ lam
  · refine ⟨0, 0, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; simp [branchProfile, h4]
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · simp [invCFourth, h4]; ring
    · constructor
      · rw [show (2 : ℝ) * (-2 + 5 * 0 - 4 * 0 + 0) = -4 by ring, abs_of_neg (by norm_num)]
        linarith
      · simp
    · constructor
      · rw [show (2 : ℝ) * (1 - 4 * 0 + 6 * 0 - 4 * 0 + 0) = 2 by ring, abs_of_pos (by norm_num)]
        linarith
      · simp
    · simp; linarith
    · simp; linarith
    · simp; linarith
    · simp; linarith
  · by_cases h23 : 2 / 3 ≤ lam
    · refine ⟨(4 - lam) / 10, 0, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j; simp [branchProfile, h4, h23]
      · rw [abs_le]; constructor <;> linarith
      · norm_num
      · norm_num
      · norm_num
      · have hx : 0 ≤ (4 - lam) / 10 := by linarith
        rw [abs_of_nonneg hx]
        simp only [invCFourth, h4, h23, ↓reduceIte, abs_zero]
        ring
      · have hx : 0 ≤ (4 - lam) / 10 := by linarith
        have hid : 2 * (-2 + 5 * ((4 - lam) / 10) - 4 * 0 + 0) = -lam := by ring
        rw [hid, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg hx]
        exact ⟨le_rfl, by ring⟩
      · have hid : 2 * (1 - 4 * ((4 - lam) / 10) + 6 * 0 - 4 * 0 + 0) = (4 * lam - 6) / 5 := by ring
        rw [hid, abs_le]
        exact ⟨⟨by linarith, by linarith⟩, by simp⟩
      · have hid : 2 * ((4 - lam) / 10 - 4 * 0 + 6 * 0 - 4 * 0) = (4 - lam) / 5 := by ring
        rw [hid, abs_le]
        exact ⟨⟨by linarith, by linarith⟩, by simp⟩
      · simp; linarith
      · simp; linarith
      · simp; linarith
    · by_cases h623 : 6 / 23 ≤ lam
      · refine ⟨(8 - 5 * lam) / 14, (6 - 9 * lam) / 28, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j; simp [branchProfile, h4, h23, h623]
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
        · norm_num
        · norm_num
        · have hx : 0 ≤ (8 - 5 * lam) / 14 := by linarith
          have hy : 0 ≤ (6 - 9 * lam) / 28 := by linarith
          rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_zero]
          simp only [invCFourth, h4, h23, h623, ↓reduceIte]
          ring
        · have hx : 0 ≤ (8 - 5 * lam) / 14 := by linarith
          have hid : 2 * (-2 + 5 * ((8 - 5 * lam) / 14) - 4 * ((6 - 9 * lam) / 28) + 0) = -lam := by ring
          rw [hid, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg hx]
          exact ⟨le_rfl, by ring⟩
        · have hy : 0 ≤ (6 - 9 * lam) / 28 := by linarith
          have hid : 2 * (1 - 4 * ((8 - 5 * lam) / 14) + 6 * ((6 - 9 * lam) / 28) - 4 * 0 + 0) = -lam := by ring
          rw [hid, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg hy]
          exact ⟨le_rfl, by ring⟩
        · have hid : 2 * ((8 - 5 * lam) / 14 - 4 * ((6 - 9 * lam) / 28) + 6 * 0 - 4 * 0) = (13 * lam - 4) / 7 := by ring
          rw [hid, abs_le]
          exact ⟨⟨by linarith, by linarith⟩, by simp⟩
        · have hid : 2 * ((6 - 9 * lam) / 28 - 4 * 0 + 6 * 0) = (6 - 9 * lam) / 14 := by ring
          rw [hid, abs_le]
          exact ⟨⟨by linarith, by linarith⟩, by simp⟩
        · simp; linarith
        · simp; linarith
      · by_cases h740 : 7 / 40 ≤ lam
        · refine ⟨(92 - 63 * lam) / 158, (36 - 59 * lam) / 158, 0, (-6 + 23 * lam) / 158,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j; simp [branchProfile, h4, h23, h623, h740]
          · rw [abs_le]; constructor <;> linarith
          · rw [abs_le]; constructor <;> linarith
          · norm_num
          · rw [abs_le]; constructor <;> linarith
          · have hx : 0 ≤ (92 - 63 * lam) / 158 := by linarith
            have hy : 0 ≤ (36 - 59 * lam) / 158 := by linarith
            have hw : (-6 + 23 * lam) / 158 ≤ 0 := by linarith
            rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_zero, abs_of_nonpos hw]
            simp only [invCFourth, h4, h23, h623, h740, ↓reduceIte]
            ring
          · have hx : 0 ≤ (92 - 63 * lam) / 158 := by linarith
            have hid : 2 * (-2 + 5 * ((92 - 63 * lam) / 158) - 4 * ((36 - 59 * lam) / 158) + 0) = -lam := by ring
            rw [hid, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg hx]
            exact ⟨le_rfl, by ring⟩
          · have hy : 0 ≤ (36 - 59 * lam) / 158 := by linarith
            have hid : 2 * (1 - 4 * ((92 - 63 * lam) / 158) + 6 * ((36 - 59 * lam) / 158) - 4 * 0 + (-6 + 23 * lam) / 158) = -lam := by ring
            rw [hid, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg hy]
            exact ⟨le_rfl, by ring⟩
          · have hid : 2 * ((92 - 63 * lam) / 158 - 4 * ((36 - 59 * lam) / 158) + 6 * 0 - 4 * ((-6 + 23 * lam) / 158)) = (81 * lam - 28) / 79 := by ring
            rw [hid, abs_le]
            exact ⟨⟨by linarith, by linarith⟩, by simp⟩
          · have hw : (-6 + 23 * lam) / 158 ≤ 0 := by linarith
            have hid : 2 * ((36 - 59 * lam) / 158 - 4 * 0 + 6 * ((-6 + 23 * lam) / 158)) = lam := by ring
            rw [hid, abs_of_nonneg (by linarith), abs_of_nonpos hw]
            exact ⟨le_rfl, by ring⟩
          · have hid : 2 * (0 - 4 * ((-6 + 23 * lam) / 158)) = (24 - 92 * lam) / 79 := by ring
            rw [hid, abs_le]; constructor <;> linarith
          · have hid : 2 * ((-6 + 23 * lam) / 158) = (-6 + 23 * lam) / 79 := by ring
            rw [hid, abs_le]; constructor <;> linarith
        · by_cases h213 : 2 / 13 ≤ lam
          · refine ⟨(16 - 27 * lam) / 22, (52 - 195 * lam) / 110, (14 - 80 * lam) / 55, (2 - 13 * lam) / 22,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro j; simp [branchProfile, h4, h23, h623, h740, h213]
            · rw [abs_le]; constructor <;> linarith
            · rw [abs_le]; constructor <;> linarith
            · rw [abs_le]; constructor <;> linarith
            · rw [abs_le]; constructor <;> linarith
            · have hx : 0 ≤ (16 - 27 * lam) / 22 := by linarith
              have hy : 0 ≤ (52 - 195 * lam) / 110 := by linarith
              have hz : 0 ≤ (14 - 80 * lam) / 55 := by linarith
              have hw : (2 - 13 * lam) / 22 ≤ 0 := by linarith
              rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg hz, abs_of_nonpos hw]
              simp only [invCFourth, h4, h23, h623, h740, h213, ↓reduceIte]
              ring
            · have hx : 0 ≤ (16 - 27 * lam) / 22 := by linarith
              have hid : 2 * (-2 + 5 * ((16 - 27 * lam) / 22) - 4 * ((52 - 195 * lam) / 110) + (14 - 80 * lam) / 55) = -lam := by ring
              rw [hid, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg hx]
              exact ⟨le_rfl, by ring⟩
            · have hy : 0 ≤ (52 - 195 * lam) / 110 := by linarith
              have hid : 2 * (1 - 4 * ((16 - 27 * lam) / 22) + 6 * ((52 - 195 * lam) / 110) - 4 * ((14 - 80 * lam) / 55) + (2 - 13 * lam) / 22) = -lam := by ring
              rw [hid, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg hy]
              exact ⟨le_rfl, by ring⟩
            · have hz : 0 ≤ (14 - 80 * lam) / 55 := by linarith
              have hid : 2 * ((16 - 27 * lam) / 22 - 4 * ((52 - 195 * lam) / 110) + 6 * ((14 - 80 * lam) / 55) - 4 * ((2 - 13 * lam) / 22)) = -lam := by ring
              rw [hid, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg hz]
              exact ⟨le_rfl, by ring⟩
            · have hw : (2 - 13 * lam) / 22 ≤ 0 := by linarith
              have hid : 2 * ((52 - 195 * lam) / 110 - 4 * ((14 - 80 * lam) / 55) + 6 * ((2 - 13 * lam) / 22)) = lam := by ring
              rw [hid, abs_of_nonneg (by linarith), abs_of_nonpos hw]
              exact ⟨le_rfl, by ring⟩
            · have hid : 2 * ((14 - 80 * lam) / 55 - 4 * ((2 - 13 * lam) / 22)) = (100 * lam - 12) / 55 := by ring
              rw [hid, abs_le]; constructor <;> linarith
            · have hid : 2 * ((2 - 13 * lam) / 22) = (2 - 13 * lam) / 11 := by ring
              rw [hid, abs_le]; constructor <;> linarith
          · refine ⟨(4 - 5 * lam) / 6, (22 - 65 * lam) / 60, (2 - 10 * lam) / 15, 0,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro j; simp [branchProfile, h4, h23, h623, h740, h213]
            · rw [abs_le]; constructor <;> linarith
            · rw [abs_le]; constructor <;> linarith
            · rw [abs_le]; constructor <;> linarith
            · norm_num
            · have hx : 0 ≤ (4 - 5 * lam) / 6 := by linarith
              have hy : 0 ≤ (22 - 65 * lam) / 60 := by linarith
              have hz : 0 ≤ (2 - 10 * lam) / 15 := by linarith
              rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg hz, abs_zero]
              simp only [invCFourth, h4, h23, h623, h740, h213, ↓reduceIte]
              ring
            · have hx : 0 ≤ (4 - 5 * lam) / 6 := by linarith
              have hid : 2 * (-2 + 5 * ((4 - 5 * lam) / 6) - 4 * ((22 - 65 * lam) / 60) + (2 - 10 * lam) / 15) = -lam := by ring
              rw [hid, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg hx]
              exact ⟨le_rfl, by ring⟩
            · have hy : 0 ≤ (22 - 65 * lam) / 60 := by linarith
              have hid : 2 * (1 - 4 * ((4 - 5 * lam) / 6) + 6 * ((22 - 65 * lam) / 60) - 4 * ((2 - 10 * lam) / 15) + 0) = -lam := by ring
              rw [hid, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg hy]
              exact ⟨le_rfl, by ring⟩
            · have hz : 0 ≤ (2 - 10 * lam) / 15 := by linarith
              have hid : 2 * ((4 - 5 * lam) / 6 - 4 * ((22 - 65 * lam) / 60) + 6 * ((2 - 10 * lam) / 15) - 4 * 0) = -lam := by ring
              rw [hid, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg hz]
              exact ⟨le_rfl, by ring⟩
            · have hid : 2 * ((22 - 65 * lam) / 60 - 4 * ((2 - 10 * lam) / 15) + 6 * 0) = (19 * lam - 2) / 6 := by ring
              rw [hid, abs_le]
              exact ⟨⟨by linarith, by linarith⟩, by simp⟩
            · have hid : 2 * ((2 - 10 * lam) / 15 - 4 * 0) = (4 - 20 * lam) / 15 := by ring
              rw [hid, abs_le]; constructor <;> linarith
            · simp; linarith

theorem six_branch_exact_kkt (N : ℕ) (hN : 6 ≤ N) (lam : ℝ) (hlam : 4 / 35 ≤ lam)
    (u : ℕ → ℝ) (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
    linfNorm N u ^ 2 * invCFourth lam ≤ bendingEnergy N u + lam * linfNorm N u * l1Norm N u := by
  set H := linfNorm N u
  have hH0 : 0 ≤ H := linfNorm_nonneg N u
  rcases eq_or_lt_of_le hH0 with hHz | hHpos
  · rw [← hHz]
    have hE0 : 0 ≤ bendingEnergy N u := bendingEnergy_nonneg N u
    nlinarith
  · have hlam0 : 0 ≤ lam := by linarith
    obtain ⟨uT, huT0, huT1, huTN, _, hred⟩ := endpoint_shift_reduction N (by omega) lam hlam0 u hu0 hu1 hHpos
    obtain ⟨x, y, z, w, _, _, _, _, _, hcost, hg1, hg2, hg3, hg4, hg5, hg6⟩ := branch_kkt_data lam hlam
    have hlow := evalVec5_global_lower_bound N hN lam hlam0 x y z w (invCFourth lam)
      hcost hg1 hg2 hg3 hg4 hg5 hg6 huT0 huT1 huTN
    have hE_diff0 : 0 ≤ bendingEnergy N (fun k => uT k - evalVec5 x y z w (N - k)) :=
      bendingEnergy_nonneg N _
    have hinv : invCFourth lam ≤ (bendingEnergy N u + lam * H * l1Norm N u) / H ^ 2 :=
      le_trans (le_add_of_nonneg_right hE_diff0) (le_trans hlow hred)
    have hH2 : 0 < H ^ 2 := sq_pos_of_pos hHpos
    have hmul := mul_le_mul_of_nonneg_left hinv hH2.le
    calc H ^ 2 * invCFourth lam
        ≤ H ^ 2 * ((bendingEnergy N u + lam * H * l1Norm N u) / H ^ 2) := hmul
      _ = bendingEnergy N u + lam * H * l1Norm N u := by field_simp [hHpos.ne']

theorem six_branch_attains (N : ℕ) (hN : 6 ≤ N) (lam : ℝ) (hlam : 4 / 35 ≤ lam) :
    witnessForward N lam 0 = 0 ∧
    witnessForward N lam 1 = 0 ∧
    linfNorm N (witnessForward N lam) = 1 ∧
    bendingEnergy N (witnessForward N lam) +
      lam * linfNorm N (witnessForward N lam) * l1Norm N (witnessForward N lam) =
        invCFourth lam := by
  obtain ⟨x, y, z, w, hv, hx1, hy1, hz1, hw_bound, hcost, _⟩ := branch_kkt_data lam hlam
  have hwf : ∀ k, k ≤ N → witnessForward N lam k = evalVec5 x y z w (N - k) := by
    intro k hk
    simp [witnessForward, hk, hv]
  have hw0 : witnessForward N lam 0 = 0 := by
    rw [hwf 0 (by omega), Nat.sub_zero]
    exact evalVec5_ge_five x y z w (by omega)
  have hw1 : witnessForward N lam 1 = 0 := by
    rw [hwf 1 (by omega)]
    exact evalVec5_ge_five x y z w (by omega)
  have hwN : witnessForward N lam N = 1 := by
    rw [hwf N (le_rfl), Nat.sub_self]
    rfl
  have hlinf : linfNorm N (witnessForward N lam) = 1 := by
    apply le_antisymm
    · unfold linfNorm
      rw [Finset.sup'_le_iff]
      intro k hk
      have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
      rw [hwf k hkN]
      rcases (by omega : N - k = 0 ∨ N - k = 1 ∨ N - k = 2 ∨ N - k = 3 ∨ N - k = 4 ∨ 5 ≤ N - k) with
        h | h | h | h | h | hj5
      · rw [h]; norm_num [evalVec5]
      · rw [h]; exact hx1
      · rw [h]; exact hy1
      · rw [h]; exact hz1
      · rw [h]; exact hw_bound
      · rw [evalVec5_ge_five x y z w hj5, abs_zero]; norm_num
    · have hmem : N ∈ Finset.Icc 0 N := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hle := abs_le_linfNorm (u := witnessForward N lam) hmem
      rw [hwN, abs_one] at hle
      exact hle
  have hE : bendingEnergy N (witnessForward N lam) = revEnergy N (evalVec5 x y z w) := by
    rw [bendingEnergy_rev_cancel N (by omega)]
    unfold revEnergy
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj2 : j + 2 ≤ N := by have := (Finset.mem_Icc.mp hj).2; omega
    dsimp only
    rw [hwf (N - j) (by omega), hwf (N - (j + 1)) (by omega), hwf (N - (j + 2)) (by omega)]
    have h0 : N - (N - j) = j := by omega
    have h1 : N - (N - (j + 1)) = j + 1 := by omega
    have h2 : N - (N - (j + 2)) = j + 2 := by omega
    rw [h0, h1, h2]
  have hL : l1Norm N (witnessForward N lam) = l1Norm N (fun k => evalVec5 x y z w (N - k)) := by
    unfold l1Norm
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [hwf k (Finset.mem_Icc.mp hk).2]
  refine ⟨hw0, hw1, hlinf, ?_⟩
  rw [hlinf, mul_one, hE, hL, evalVec5_revEnergy N hN x y z w, evalVec5_l1Norm_rev N hN x y z w]
  exact hcost

theorem negative_island_strict (lam : ℝ) (hlo : 7 / 40 < lam) (hhi : lam < 6 / 23) :
    branchProfile lam 0 = 1 ∧
    0 < branchProfile lam 1 ∧
    0 < branchProfile lam 2 ∧
    branchProfile lam 3 = 0 ∧
    branchProfile lam 4 < 0 := by
  have hn4 : ¬ 4 ≤ lam := by linarith
  have hn23 : ¬ 2 / 3 ≤ lam := by linarith
  have hn623 : ¬ 6 / 23 ≤ lam := by linarith
  have h740 : 7 / 40 ≤ lam := by linarith
  simp only [branchProfile, hn4, hn23, hn623, h740, ↓reduceIte, evalVec5]
  refine ⟨trivial, ?_, ?_, trivial, ?_⟩ <;> linarith

end FourthOrderCascade
