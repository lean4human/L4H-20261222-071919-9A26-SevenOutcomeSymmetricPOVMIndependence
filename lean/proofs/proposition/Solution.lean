import Target


open scoped BigOperators

lemma measurement_spans {N : ℕ} (v : Fin N → Fin 4 → ℂ)
    (hv : rankOneMeasurement v) : Submodule.span ℂ (Set.range v) = ⊤ := by
  classical
  have hsum (x : Fin 4 → ℂ) :
      (∑ a, (∑ j : Fin 4, star (v a j) * x j) • v a) = x := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      (∑ a, (∑ j : Fin 4, star (v a j) * x j) * v a i) =
          ∑ a, ∑ j : Fin 4, (v a i * star (v a j)) * x j := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ j : Fin 4, (∑ a, v a i * star (v a j)) * x j := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
      _ = ∑ j : Fin 4, (if i = j then (1 : ℂ) else 0) * x j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hv.2 i j]
      _ = x i := by simp
  apply top_unique
  intro x _
  rw [← hsum x]
  apply Submodule.sum_mem
  intro a _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

lemma measurement_card {N : ℕ} (v : Fin N → Fin 4 → ℂ)
    (hv : rankOneMeasurement v) : 4 ≤ N := by
  have h := finrank_range_le_card (R := ℂ) v
  change Module.finrank ℂ (Submodule.span ℂ (Set.range v)) ≤ Fintype.card (Fin N) at h
  rw [measurement_spans v hv, finrank_top, Module.finrank_pi] at h
  simpa using h

lemma spark_small {N : ℕ} (v : Fin N → Fin 4 → ℂ) (hN : 4 ≤ N)
    (hv : everyFourSpan v) (s : Finset (Fin N)) (hs : s.card ≤ 4) :
    LinearIndepOn ℂ v (s : Set (Fin N)) := by
  classical
  obtain ⟨t, hst, _, ht⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ s) hs (by simpa using hN : 4 ≤ (Finset.univ : Finset (Fin N)).card)
  have hi : LinearIndepOn ℂ v (t : Set (Fin N)) := by
    unfold LinearIndepOn
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have heq : Set.range (fun i : t => v i) = v '' (t : Set (Fin N)) := by
        ext x
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨i, i.property, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨⟨i, hi⟩, rfl⟩
      change ⊤ ≤ Submodule.span ℂ (Set.range fun i : t => v i)
      rw [heq, hv t ht]
    · simp [Fintype.card_coe, ht]
  exact hi.mono (by exact_mod_cast hst)

lemma separate_three {N : ℕ} (v : Fin N → Fin 4 → ℂ) (hN : 4 ≤ N)
    (hv : everyFourSpan v) (s : Finset (Fin N)) (hs : s.card ≤ 3)
    (a : Fin N) (ha : a ∉ s) :
    ∃ f : (Fin 4 → ℂ) →ₗ[ℂ] ℂ, f (v a) ≠ 0 ∧ ∀ b ∈ s, f (v b) = 0 := by
  classical
  have hi := spark_small v hN hv (insert a s) (by rw [Finset.card_insert_of_notMem ha]; omega)
  have hm : v a ∉ Submodule.span ℂ (v '' (s : Set (Fin N))) := by
    apply LinearIndepOn.notMem_span_of_insert (by simpa only [Finset.coe_insert] using hi)
    exact ha
  obtain ⟨f, hf, hfspan⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hm (inferInstance)
  refine ⟨f, hf, ?_⟩
  intro b hb
  have hb' : v b ∈ Submodule.span ℂ (v '' (s : Set (Fin N))) :=
    Submodule.subset_span ⟨b, hb, rfl⟩
  have hmap := Submodule.mem_map_of_mem (f := f) hb'
  rw [hfspan, Submodule.mem_bot] at hmap
  exact hmap

def matrixContract (f g : (Fin 4 → ℂ) →ₗ[ℂ] ℂ) :
    (Fin 4 → Fin 4 → ℂ) →ₗ[ℂ] ℂ where
  toFun M := f (fun i => g (M i))
  map_add' A B := by
    change f (fun i => g (A i + B i)) = _
    simp_rw [map_add]
    exact map_add f (fun i => g (A i)) (fun i => g (B i))
  map_smul' c A := by
    change f (fun i => g (c • A i)) = _
    simp_rw [map_smul]
    exact map_smul f c (fun i => g (A i))

lemma matrixContract_prod (f g : (Fin 4 → ℂ) →ₗ[ℂ] ℂ) (x : Fin 4 → ℂ) :
    matrixContract f g (symmetricProduct x) = f x * g x := by
  change f (fun i => g (fun j => x i * x j)) = _
  have h : (fun i => g (fun j => x i * x j)) = g x • x := by
    funext i
    change g (x i • x) = g x * x i
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [h, map_smul, smul_eq_mul, mul_comm]

theorem wishpool_solution : wishpool_target_prop := by
  intro N v hn hm hv
  classical
  have hfour := measurement_card v hm
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  let u : Finset (Fin N) := Finset.univ.erase a
  have hu : u.card ≤ 6 := by simp [u, Finset.card_erase_of_mem]; omega
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq
    (Nat.min_le_right 3 u.card : min 3 u.card ≤ u.card)
  let t := u \ s
  have hs3 : s.card ≤ 3 := by rw [hcard]; exact Nat.min_le_left ..
  have ht3 : t.card ≤ 3 := by
    dsimp [t]
    rw [Finset.card_sdiff_of_subset hs, hcard]
    omega
  have haU : a ∉ u := by simp [u]
  have has : a ∉ s := fun ha => haU (hs ha)
  have hat : a ∉ t := by simp [t, haU]
  obtain ⟨f, hf, hfs⟩ := separate_three v hfour hv s hs3 a has
  obtain ⟨g, hg, hgt⟩ := separate_three v hfour hv t ht3 a hat
  have hsumm : ∑ b, c b * (f (v b) * g (v b)) = 0 := by
    have e := congrArg (matrixContract f g) hc
    simpa only [map_sum, map_smul, matrixContract_prod, smul_eq_mul, map_zero] using e
  have hone : (∑ b, c b * (f (v b) * g (v b))) = c a * (f (v a) * g (v a)) := by
    apply Finset.sum_eq_single a
    · intro b _ hb
      have hbU : b ∈ u := by simp [u, hb]
      by_cases hbs : b ∈ s
      · rw [hfs b hbs]; simp
      · have hbt : b ∈ t := Finset.mem_sdiff.mpr ⟨hbU, hbs⟩
        rw [hgt b hbt]; simp
    · simp
  rw [hone] at hsumm
  exact (mul_eq_zero.mp hsumm).resolve_right (mul_ne_zero hf hg)


