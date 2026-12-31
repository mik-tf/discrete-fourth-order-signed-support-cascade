import FourthOrderCascade.Defs

namespace FourthOrderCascade

lemma sum_Icc_split {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc a c, f k =
      (∑ k ∈ Finset.Icc a b, f k) + ∑ k ∈ Finset.Icc (b + 1) c, f k := by
  have h_disj : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  have h_union : Finset.Icc a b ∪ Finset.Icc (b + 1) c = Finset.Icc a c := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [← h_union, Finset.sum_union h_disj]

lemma sum_Icc_shift (d m : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc (d + 1) (d + m), f (k - d) = ∑ j ∈ Finset.Icc 1 m, f j := by
  refine Finset.sum_bij (fun k _ => k - d) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro k1 hk1 k2 hk2 h
    rw [Finset.mem_Icc] at hk1 hk2
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨d + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k _
    rfl

theorem subgradient_nonneg (g lam v eta : ℝ) (_hlam : 0 ≤ lam)
    (hg_bound : |g| ≤ lam) (hg_eq : g * v = -lam * |v|) :
    0 ≤ g * eta + lam * (|v + eta| - |v|) := by
  have h1 : g * eta + lam * (|v + eta| - |v|) =
      (g * (v + eta) + lam * |v + eta|) - (g * v + lam * |v|) := by ring
  have h2 : g * v + lam * |v| = 0 := by linarith
  have h3 : -g * (v + eta) ≤ lam * |v + eta| := by
    calc -g * (v + eta) ≤ |(-g) * (v + eta)| := le_abs_self _
      _ = |g| * |v + eta| := by rw [abs_mul, abs_neg]
      _ ≤ lam * |v + eta| := mul_le_mul_of_nonneg_right hg_bound (abs_nonneg _)
  linarith

theorem bendingEnergy_eq_revEnergy (N : ℕ) (hN : 2 ≤ N) (v : ℕ → ℝ) :
    bendingEnergy N (fun k => v (N - k)) = revEnergy N v := by
  unfold bendingEnergy revEnergy
  refine Finset.sum_bij (fun k _ => N - 1 - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro k1 hk1 k2 hk2 h
    rw [Finset.mem_Icc] at hk1 hk2
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨N - 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have h1 : N - (k + 1) = N - 1 - k := by omega
    have h2 : N - k = (N - 1 - k) + 1 := by omega
    have h3 : N - (k - 1) = (N - 1 - k) + 2 := by omega
    dsimp only
    rw [h1, h2, h3]

theorem bending_bregman_identity (N : ℕ) (hN : 3 ≤ N) (v eta : ℕ → ℝ)
    (h0 : eta 0 = 0) (hN1 : eta (N - 1) = 0) (hN0 : eta N = 0) :
    revEnergy N (fun j => v j + eta j) - revEnergy N v =
      revEnergy N eta + ∑ j ∈ Finset.Icc 1 (N - 2), revGrad v j * eta j := by
  have hexp :
      revEnergy N (fun j => v j + eta j) - revEnergy N v =
        revEnergy N eta + 2 * ∑ j ∈ Finset.Icc 0 (N - 2), revDiff2 v j * revDiff2 eta j := by
    unfold revEnergy revDiff2
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have hsplit :
      2 * ∑ j ∈ Finset.Icc 0 (N - 2), revDiff2 v j * revDiff2 eta j =
        (∑ j ∈ Finset.Icc 0 (N - 2), 2 * revDiff2 v j * eta j) -
          (∑ j ∈ Finset.Icc 0 (N - 2), 4 * revDiff2 v j * eta (j + 1)) +
          (∑ j ∈ Finset.Icc 0 (N - 2), 2 * revDiff2 v j * eta (j + 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold revDiff2
    ring
  have hS1 :
      ∑ j ∈ Finset.Icc 0 (N - 2), 2 * revDiff2 v j * eta j =
        ∑ j ∈ Finset.Icc 1 (N - 2), 2 * revDiff2 v j * eta j := by
    rw [sum_Icc_split (b := 0) (by omega) (by omega)]
    have hfirst : ∑ j ∈ Finset.Icc 0 0, 2 * revDiff2 v j * eta j = 0 := by simp [h0]
    rw [hfirst, zero_add]
  have hS2 :
      ∑ j ∈ Finset.Icc 0 (N - 2), 4 * revDiff2 v j * eta (j + 1) =
        ∑ j ∈ Finset.Icc 1 (N - 2),
          (if 1 ≤ j then 4 * revDiff2 v (j - 1) else 0) * eta j := by
    have hshift :
        ∑ j ∈ Finset.Icc 0 (N - 2), 4 * revDiff2 v j * eta (j + 1) =
          ∑ m ∈ Finset.Icc 1 (N - 1), 4 * revDiff2 v (m - 1) * eta m := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro j1 _ j2 _ h
        omega
      · intro m hm
        rw [Finset.mem_Icc] at hm
        refine ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _
        simp
    rw [hshift, sum_Icc_split (by omega) (by omega : N - 2 ≤ N - 1)]
    have hlast : ∑ m ∈ Finset.Icc (N - 2 + 1) (N - 1), 4 * revDiff2 v (m - 1) * eta m = 0 := by
      have heq : N - 2 + 1 = N - 1 := by omega
      rw [heq, Finset.Icc_self, Finset.sum_singleton, hN1, mul_zero]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    simp [hj1]
  have hS3 :
      ∑ j ∈ Finset.Icc 0 (N - 2), 2 * revDiff2 v j * eta (j + 2) =
        ∑ j ∈ Finset.Icc 1 (N - 2),
          (if 2 ≤ j then 2 * revDiff2 v (j - 2) else 0) * eta j := by
    have hshift :
        ∑ j ∈ Finset.Icc 0 (N - 2), 2 * revDiff2 v j * eta (j + 2) =
          ∑ m ∈ Finset.Icc 2 N, 2 * revDiff2 v (m - 2) * eta m := by
      refine Finset.sum_bij (fun j _ => j + 2) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro j1 _ j2 _ h
        omega
      · intro m hm
        rw [Finset.mem_Icc] at hm
        refine ⟨m - 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _
        simp
    rw [hshift]
    by_cases hN3 : N = 3
    · subst hN3
      have h23 : Finset.Icc 2 3 = {2, 3} := by decide
      have h11 : Finset.Icc 1 (3 - 2) = {1} := by decide
      rw [h23, h11]
      simp [hN1, hN0]
    · have hN4 : 4 ≤ N := by omega
      rw [sum_Icc_split (by omega : 2 ≤ N - 2 + 1) (by omega : N - 2 ≤ N)]
      have htail : ∑ m ∈ Finset.Icc (N - 2 + 1) N, 2 * revDiff2 v (m - 2) * eta m = 0 := by
        refine Finset.sum_eq_zero (fun m hm => ?_)
        rw [Finset.mem_Icc] at hm
        have hm_or : m = N - 1 ∨ m = N := by omega
        rcases hm_or with rfl | rfl
        · simp [hN1]
        · simp [hN0]
      rw [htail, add_zero]
      have h1split : Finset.Icc 1 (N - 2) = insert 1 (Finset.Icc 2 (N - 2)) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [h1split, Finset.sum_insert (by simp)]
      have hj1_zero : (if (2 : ℕ) ≤ 1 then 2 * revDiff2 v (1 - 2) else 0) * eta 1 = 0 := by simp
      rw [hj1_zero, zero_add]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      simp [hj2]
  rw [hexp, hsplit, hS1, hS2, hS3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold revGrad
  split_ifs <;> ring

theorem bending_energy_pos_of_nonzero (N : ℕ) (hN : 2 ≤ N) (eta : ℕ → ℝ)
    (h0 : eta 0 = 0) (h1 : eta 1 = 0) (hne : ∃ k ∈ Finset.Icc 0 N, eta k ≠ 0) :
    0 < bendingEnergy N eta := by
  have hnn := bendingEnergy_nonneg N eta
  rcases eq_or_lt_of_le hnn with hzero | hpos
  · exfalso
    have hterms : ∀ k ∈ Finset.Icc 1 (N - 1),
        (eta (k + 1) - 2 * eta k + eta (k - 1)) ^ 2 = 0 := by
      rw [bendingEnergy] at hzero
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hzero.symm
    have hrec : ∀ k, 1 ≤ k → k ≤ N - 1 → eta (k + 1) = 2 * eta k - eta (k - 1) := by
      intro k hk1 hk2
      have hsq := hterms k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
      have hlin := sq_eq_zero_iff.mp hsq
      linarith
    have hall : ∀ k, k ≤ N → eta k = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        rcases k with _ | _ | k
        · exact h0
        · exact h1
        · have hk1 : 1 ≤ k + 1 := by omega
          have hk2 : k + 1 ≤ N - 1 := by omega
          have hr := hrec (k + 1) hk1 hk2
          have ih1 := ih (k + 1) (by omega) (by omega)
          have ih0 := ih k (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at hr
          linarith
    obtain ⟨k, hk_mem, hk_ne⟩ := hne
    exact hk_ne (hall k (Finset.mem_Icc.mp hk_mem).2)
  · exact hpos

theorem endpoint_shift_reduction (N : ℕ) (hN : 2 ≤ N) (lam : ℝ) (hlam : 0 ≤ lam)
    (u : ℕ → ℝ) (hu0 : u 0 = 0) (hu1 : u 1 = 0) (hHpos : 0 < linfNorm N u) :
    ∃ uT : ℕ → ℝ,
      uT 0 = 0 ∧
      uT 1 = 0 ∧
      uT N = 1 ∧
      (∀ k ≤ N, |uT k| ≤ 1) ∧
      bendingEnergy N uT + lam * l1Norm N uT ≤
        (bendingEnergy N u + lam * linfNorm N u * l1Norm N u) / (linfNorm N u) ^ 2 := by
  set H := linfNorm N u
  obtain ⟨m, hm_mem, hm_eq⟩ := exists_mem_eq_linfNorm N u
  have hmN : m ≤ N := (Finset.mem_Icc.mp hm_mem).2
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm_or : m = 0 ∨ m = 1 := by omega
    rcases hm_or with rfl | rfl
    · rw [hu0, abs_zero] at hm_eq; linarith
    · rw [hu1, abs_zero] at hm_eq; linarith
  set s : ℝ := if 0 ≤ u m then 1 else -1
  have hs_sq : s ^ 2 = 1 := by
    dsimp [s]
    split_ifs <;> norm_num
  have hs_abs : |s| = 1 := by
    dsimp [s]
    split_ifs <;> norm_num
  have hsu : s * u m = H := by
    dsimp [s, H]
    split_ifs with h
    · rw [one_mul, ← hm_eq, abs_of_nonneg h]
    · have hlt : u m < 0 := lt_of_not_ge h
      rw [← hm_eq, abs_of_neg hlt]
      ring
  set d := N - m
  set uT : ℕ → ℝ := fun k => if k ≤ d then 0 else s * u (k - d) / H
  refine ⟨uT, ?_, ?_, ?_, ?_, ?_⟩
  · simp [uT]
  · by_cases h1d : 1 ≤ d
    · simp [uT, h1d]
    · have hd0 : d = 0 := by omega
      simp [uT, hd0, hu1]
  · have hNd : ¬ N ≤ d := by omega
    dsimp [uT]
    simp only [hNd, ↓reduceIte]
    have hsub : N - d = m := by omega
    rw [hsub, hsu, div_self hHpos.ne']
  · intro k hk
    dsimp [uT]
    split_ifs with hkd
    · norm_num
    · have hmem : k - d ∈ Finset.Icc 0 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hle := abs_le_linfNorm (u := u) hmem
      rw [abs_div, abs_mul, hs_abs, one_mul, abs_of_pos hHpos]
      exact (div_le_one hHpos).mpr hle
  · have hL_uT : l1Norm N uT ≤ l1Norm N u / H := by
      unfold l1Norm
      rw [sum_Icc_split (by omega : 0 ≤ d + 1) (by omega : d ≤ N)]
      have hleft : ∑ k ∈ Finset.Icc 0 d, |uT k| = 0 := by
        refine Finset.sum_eq_zero (fun k hk => ?_)
        have hk_le : k ≤ d := (Finset.mem_Icc.mp hk).2
        simp [uT, hk_le]
      rw [hleft, zero_add]
      have hdm : d + m = N := by omega
      have hrng : Finset.Icc (d + 1) N = Finset.Icc (d + 1) (d + m) := by rw [hdm]
      rw [hrng]
      have hcongr :
          ∑ k ∈ Finset.Icc (d + 1) (d + m), |uT k| =
            ∑ k ∈ Finset.Icc (d + 1) (d + m), |u (k - d)| / H := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hkd : ¬ k ≤ d := by have := (Finset.mem_Icc.mp hk).1; omega
        dsimp [uT]
        simp only [hkd, ↓reduceIte, abs_div, abs_mul, hs_abs, one_mul, abs_of_pos hHpos]
      rw [hcongr, sum_Icc_shift d m (fun j => |u j| / H), ← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ hHpos.le
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc (by omega) hmN) (fun _ _ _ => abs_nonneg _)
    have hE_uT : bendingEnergy N uT ≤ bendingEnergy N u / H ^ 2 := by
      unfold bendingEnergy
      by_cases hdN : d ≤ N - 1
      · rw [sum_Icc_split (by omega : 1 ≤ d + 1) hdN]
        have hleft : ∑ k ∈ Finset.Icc 1 d, (uT (k + 1) - 2 * uT k + uT (k - 1)) ^ 2 = 0 := by
          refine Finset.sum_eq_zero (fun k hk => ?_)
          rw [Finset.mem_Icc] at hk
          have hk_le : k ≤ d := hk.2
          have hk1_le : k - 1 ≤ d := by omega
          have huk : uT k = 0 := by simp [uT, hk_le]
          have huk1 : uT (k - 1) = 0 := by simp [uT, hk1_le]
          have hukp : uT (k + 1) = 0 := by
            dsimp [uT]
            split_ifs with hkp
            · rfl
            · have hsub : k + 1 - d = 1 := by omega
              rw [hsub, hu1, mul_zero, zero_div]
          rw [huk, huk1, hukp]
          ring
        rw [hleft, zero_add]
        have hdm : d + (m - 1) = N - 1 := by omega
        have hrng : Finset.Icc (d + 1) (N - 1) = Finset.Icc (d + 1) (d + (m - 1)) := by rw [hdm]
        rw [hrng]
        have hcongr :
            ∑ k ∈ Finset.Icc (d + 1) (d + (m - 1)), (uT (k + 1) - 2 * uT k + uT (k - 1)) ^ 2 =
              ∑ k ∈ Finset.Icc (d + 1) (d + (m - 1)),
                (u (k - d + 1) - 2 * u (k - d) + u (k - d - 1)) ^ 2 / H ^ 2 := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hkd : ¬ k ≤ d := by have := (Finset.mem_Icc.mp hk).1; omega
          have hkp : ¬ k + 1 ≤ d := by have := (Finset.mem_Icc.mp hk).1; omega
          have hsubp : k + 1 - d = k - d + 1 := by omega
          dsimp [uT]
          by_cases hkm : k - 1 ≤ d
          · have hsubm : k - d - 1 = 0 := by omega
            simp only [hkd, hkp, hkm, ↓reduceIte, hsubp, hsubm, hu0]
            calc (s * u (k - d + 1) / H - 2 * (s * u (k - d) / H) + 0) ^ 2
                = s ^ 2 * (u (k - d + 1) - 2 * u (k - d) + 0) ^ 2 / H ^ 2 := by ring
              _ = (u (k - d + 1) - 2 * u (k - d) + 0) ^ 2 / H ^ 2 := by rw [hs_sq, one_mul]
          · have hsubm : k - 1 - d = k - d - 1 := by omega
            simp only [hkd, hkp, hkm, ↓reduceIte, hsubp, hsubm]
            calc (s * u (k - d + 1) / H - 2 * (s * u (k - d) / H) + s * u (k - d - 1) / H) ^ 2
                = s ^ 2 * (u (k - d + 1) - 2 * u (k - d) + u (k - d - 1)) ^ 2 / H ^ 2 := by ring
              _ = (u (k - d + 1) - 2 * u (k - d) + u (k - d - 1)) ^ 2 / H ^ 2 := by
                    rw [hs_sq, one_mul]
        rw [hcongr, sum_Icc_shift d (m - 1) (fun r => (u (r + 1) - 2 * u r + u (r - 1)) ^ 2 / H ^ 2)]
        rw [← Finset.sum_div]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg H)
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (by omega)) (fun _ _ _ => sq_nonneg _)
      · exfalso; omega
    calc
      bendingEnergy N uT + lam * l1Norm N uT
          ≤ bendingEnergy N u / H ^ 2 + lam * (l1Norm N u / H) :=
            add_le_add hE_uT (mul_le_mul_of_nonneg_left hL_uT hlam)
      _ = (bendingEnergy N u + lam * H * l1Norm N u) / H ^ 2 := by
            field_simp [hHpos.ne']

end FourthOrderCascade
