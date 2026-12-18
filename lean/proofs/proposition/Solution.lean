import Target

private lemma lvCoord_eq {F : Type*} [Field F] (n i : ℕ) (hi : i < n) :
    lvCoord F n i = algebraMap (MvPolynomial (Fin n) F) (LVFunctionField F n) (MvPolynomial.X ⟨i, hi⟩) := by
  change algebraMap (MvPolynomial (Fin n) F) (LVFunctionField F n)
      (if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0) = _
  simp [hi]

private lemma lvCoord_ne_zero {F : Type*} [Field F] (n i : ℕ) (hi : i < n) :
    lvCoord F n i ≠ 0 := by
  rw [lvCoord_eq n i hi]
  intro h
  have hinj := IsFractionRing.injective (MvPolynomial (Fin n) F) (LVFunctionField F n)
  have hx0 : (MvPolynomial.X ⟨i, hi⟩ : MvPolynomial (Fin n) F) = 0 := hinj (by rw [map_zero]; exact h)
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin n => (1 : F))) hx0
  simp at hev

private lemma lvPartialSum_sub_ne_zero {F : Type*} [Field F] (n a b : ℕ) (hab : a < b) (hb : b ≤ n) :
    lvPartialSum F n b - lvPartialSum F n a ≠ 0 := by
  unfold lvPartialSum
  have hsub : (∑ j ∈ Finset.range b, lvCoord F n j) - (∑ j ∈ Finset.range a, lvCoord F n j) =
      ∑ j ∈ Finset.Ico a b, lvCoord F n j := by
    have hsplit := Finset.sum_range_add_sum_Ico (fun j => lvCoord F n j) (le_of_lt hab)
    rw [← hsplit]; abel
  rw [hsub]
  have halg : (∑ j ∈ Finset.Ico a b, lvCoord F n j) =
      algebraMap (MvPolynomial (Fin n) F) (LVFunctionField F n)
        (∑ j ∈ Finset.Ico a b, if hj : j < n then MvPolynomial.X ⟨j, hj⟩ else 0) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j < n := lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hb
    rw [lvCoord_eq n j hjn]
    simp [hjn]
  rw [halg]
  intro h
  have hinj := IsFractionRing.injective (MvPolynomial (Fin n) F) (LVFunctionField F n)
  have hp0 : (∑ j ∈ Finset.Ico a b, if hj : j < n then (MvPolynomial.X ⟨j, hj⟩ : MvPolynomial (Fin n) F) else 0) = 0 :=
    hinj (by rw [map_zero]; exact h)
  have hev := congrArg (MvPolynomial.eval (fun k : Fin n => if k.val = a then (1 : F) else 0)) hp0
  rw [map_sum, map_zero] at hev
  have h1 : (∑ j ∈ Finset.Ico a b, MvPolynomial.eval (fun k : Fin n => if k.val = a then (1 : F) else 0)
      (if hj : j < n then MvPolynomial.X ⟨j, hj⟩ else 0)) = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Ico.mpr ⟨le_refl a, hab⟩)]
    have han : a < n := lt_of_lt_of_le hab hb
    have hrest : ∑ j ∈ (Finset.Ico a b).erase a,
        MvPolynomial.eval (fun k : Fin n => if k.val = a then (1 : F) else 0)
          (if hj : j < n then MvPolynomial.X ⟨j, hj⟩ else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hja : j ≠ a := Finset.ne_of_mem_erase hj
      have hjn : j < n := lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_of_mem_erase hj)).2 hb
      simp [hjn, hja]
    rw [hrest, add_zero]
    simp [han]
  rw [h1] at hev
  exact one_ne_zero hev

private lemma lvPartialSum_ne_zero {F : Type*} [Field F] (n a : ℕ) (ha : 0 < a) (han : a ≤ n) :
    lvPartialSum F n a ≠ 0 := by
  have h := lvPartialSum_sub_ne_zero (F := F) n 0 a ha han
  simpa [lvPartialSum] using h

private lemma deriv_div_eq {F K : Type*} [Field F] [Field K] [Algebra F K]
    (D : Derivation F K K) (a b : K) (hb : b ≠ 0) :
    D (a / b) = (D a * b - a * D b) / b ^ 2 := by
  have hmul : D (a / b) * b + (a / b) * D b = D a := by
    have h := D.leibniz (a / b) b
    rw [div_mul_cancel₀ a hb] at h
    simpa [smul_eq_mul, mul_comm, add_comm] using h.symm
  have h1 : D (a / b) * b ^ 2 = D a * b - a * D b := by
    calc D (a / b) * b ^ 2 = (D (a / b) * b) * b := by ring
      _ = (D a - (a / b) * D b) * b := by rw [← hmul]; ring
      _ = D a * b - ((a / b) * b) * D b := by ring
      _ = D a * b - a * D b := by rw [div_mul_cancel₀ a hb]
  rw [eq_div_iff (pow_ne_zero 2 hb)]
  exact h1

private lemma deriv_inv_eq {F K : Type*} [Field F] [Field K] [Algebra F K]
    (D : Derivation F K K) (a : K) (ha : a ≠ 0) :
    D a⁻¹ = -D a / a ^ 2 := by
  have h := deriv_div_eq D 1 a ha
  simpa using h

private lemma deriv_prod_eq {F K ι : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq ι]
    (D : Derivation F K K) (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    D (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, D (f i) / f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, D.leibniz]
    have ha : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [ih hs]
    simp only [smul_eq_mul]
    field_simp [ha]
    ring

private lemma deriv_lvPartialSum {F : Type*} [Field F] (n : ℕ)
    (D : Derivation F (LVFunctionField F n) (LVFunctionField F n))
    (hD : ∀ i : Fin n, D (lvCoord F n i.val) = lvCoord F n i.val *
      (lvPartialSum F n n - lvPartialSum F n (i.val + 1) - lvPartialSum F n i.val))
    (m : ℕ) (hm : m ≤ n) :
    D (lvPartialSum F n m) = lvPartialSum F n m * (lvPartialSum F n n - lvPartialSum F n m) := by
  induction m with
  | zero => simp [lvPartialSum]
  | succ k ih =>
    have hkn : k < n := hm
    have hstep : lvPartialSum F n (k + 1) = lvPartialSum F n k + lvCoord F n k := by
      unfold lvPartialSum
      rw [Finset.sum_range_succ]
    rw [hstep, map_add, ih (le_of_lt hkn), hD ⟨k, hkn⟩, hstep]
    ring

private lemma deriv_ratio_succ {F : Type*} [Field F] (n : ℕ)
    (D : Derivation F (LVFunctionField F n) (LVFunctionField F n))
    (hD : ∀ i : Fin n, D (lvCoord F n i.val) = lvCoord F n i.val *
      (lvPartialSum F n n - lvPartialSum F n (i.val + 1) - lvPartialSum F n i.val))
    (j : ℕ) (hj : j + 1 < n) :
    D (lvCoord F n (j + 1) / lvCoord F n j) / (lvCoord F n (j + 1) / lvCoord F n j) =
      lvPartialSum F n j - lvPartialSum F n (j + 2) := by
  have hj0 : lvCoord F n j ≠ 0 := lvCoord_ne_zero n j (by omega)
  have hj1 : lvCoord F n (j + 1) ≠ 0 := lvCoord_ne_zero n (j + 1) hj
  rw [deriv_div_eq D _ _ hj0, hD ⟨j + 1, hj⟩, hD ⟨j, by omega⟩]
  field_simp [hj0, hj1]
  ring

private lemma deriv_ratio_pred {F : Type*} [Field F] (n : ℕ)
    (D : Derivation F (LVFunctionField F n) (LVFunctionField F n))
    (hD : ∀ i : Fin n, D (lvCoord F n i.val) = lvCoord F n i.val *
      (lvPartialSum F n n - lvPartialSum F n (i.val + 1) - lvPartialSum F n i.val))
    (j : ℕ) (hj : j + 1 < n) :
    D (lvCoord F n j / lvCoord F n (j + 1)) / (lvCoord F n j / lvCoord F n (j + 1)) =
      lvPartialSum F n (j + 2) - lvPartialSum F n j := by
  have hj0 : lvCoord F n j ≠ 0 := lvCoord_ne_zero n j (by omega)
  have hj1 : lvCoord F n (j + 1) ≠ 0 := lvCoord_ne_zero n (j + 1) hj
  rw [deriv_div_eq D _ _ hj1, hD ⟨j + 1, hj⟩, hD ⟨j, by omega⟩]
  field_simp [hj0, hj1]
  ring

private lemma telescope_Ico {K : Type*} [AddCommGroup K] (f : ℕ → K) (a b : ℕ) (hab : a ≤ b) :
    ∑ s ∈ Finset.Ico a b, (f s - f (s + 1)) = f a - f b := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; simp
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hak : a ≤ k := Nat.le_of_lt_succ hlt
      rw [Finset.sum_Ico_succ_top hak, ih hak]
      abel

private lemma telescope_range {K : Type*} [AddCommGroup K] (f : ℕ → K) (m : ℕ) :
    ∑ s ∈ Finset.range m, (f (s + 1) - f s) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    abel

private lemma deriv_lvForward {F : Type*} [Field F] (n : ℕ) (hn : 2 ≤ n)
    (D : Derivation F (LVFunctionField F n) (LVFunctionField F n))
    (hD : ∀ i : Fin n, D (lvCoord F n i.val) = lvCoord F n i.val *
      (lvPartialSum F n n - lvPartialSum F n (i.val + 1) - lvPartialSum F n i.val))
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ lvHalf n) :
    D (lvForward F n k) = 0 := by
  unfold lvForward
  by_cases hodd : n % 2 = 1
  · simp only [hodd, ↓reduceIte]
    have h2m : 2 * lvHalf n - 1 = n := by unfold lvHalf; omega
    have hle : 2 * k - 1 ≤ n := by unfold lvHalf at hk2; omega
    rw [D.leibniz, deriv_lvPartialSum n D hD (2 * k - 1) hle]
    have hprod_ne : ∀ s ∈ Finset.Ico k (lvHalf n),
        lvCoord F n (2 * s) / lvCoord F n (2 * s - 1) ≠ 0 := by
      intro s hs
      have hs1 := (Finset.mem_Ico.mp hs).1
      have hs2 := (Finset.mem_Ico.mp hs).2
      exact div_ne_zero (lvCoord_ne_zero n (2 * s) (by unfold lvHalf at hs2; omega))
        (lvCoord_ne_zero n (2 * s - 1) (by unfold lvHalf at hs2; omega))
    rw [deriv_prod_eq D _ _ hprod_ne]
    have hsum : ∑ s ∈ Finset.Ico k (lvHalf n),
        D (lvCoord F n (2 * s) / lvCoord F n (2 * s - 1)) /
          (lvCoord F n (2 * s) / lvCoord F n (2 * s - 1)) =
        lvPartialSum F n (2 * k - 1) - lvPartialSum F n n := by
      have hcongr : ∀ s ∈ Finset.Ico k (lvHalf n),
          D (lvCoord F n (2 * s) / lvCoord F n (2 * s - 1)) /
            (lvCoord F n (2 * s) / lvCoord F n (2 * s - 1)) =
          lvPartialSum F n (2 * s - 1) - lvPartialSum F n (2 * (s + 1) - 1) := by
        intro s hs
        have hs1 := (Finset.mem_Ico.mp hs).1
        have hs2 := (Finset.mem_Ico.mp hs).2
        have h1 : 2 * s - 1 + 1 = 2 * s := by omega
        have h2 : 2 * s - 1 + 2 = 2 * (s + 1) - 1 := by omega
        have hlt : 2 * s - 1 + 1 < n := by unfold lvHalf at hs2; omega
        have h := deriv_ratio_succ n D hD (2 * s - 1) hlt
        rwa [h1, h2] at h
      rw [Finset.sum_congr rfl hcongr,
        telescope_Ico (fun s => lvPartialSum F n (2 * s - 1)) k (lvHalf n) hk2, h2m]
    rw [hsum]
    simp only [smul_eq_mul]
    ring
  · simp only [hodd, ↓reduceIte]
    have h2m : 2 * lvHalf n = n := by unfold lvHalf; omega
    have hle : 2 * k ≤ n := by unfold lvHalf at hk2; omega
    rw [D.leibniz, deriv_lvPartialSum n D hD (2 * k) hle]
    have hprod_ne : ∀ s ∈ Finset.Ico k (lvHalf n),
        lvCoord F n (2 * s + 1) / lvCoord F n (2 * s) ≠ 0 := by
      intro s hs
      have hs2 := (Finset.mem_Ico.mp hs).2
      exact div_ne_zero (lvCoord_ne_zero n (2 * s + 1) (by unfold lvHalf at hs2; omega))
        (lvCoord_ne_zero n (2 * s) (by unfold lvHalf at hs2; omega))
    rw [deriv_prod_eq D _ _ hprod_ne]
    have hsum : ∑ s ∈ Finset.Ico k (lvHalf n),
        D (lvCoord F n (2 * s + 1) / lvCoord F n (2 * s)) /
          (lvCoord F n (2 * s + 1) / lvCoord F n (2 * s)) =
        lvPartialSum F n (2 * k) - lvPartialSum F n n := by
      have hcongr : ∀ s ∈ Finset.Ico k (lvHalf n),
          D (lvCoord F n (2 * s + 1) / lvCoord F n (2 * s)) /
            (lvCoord F n (2 * s + 1) / lvCoord F n (2 * s)) =
          lvPartialSum F n (2 * s) - lvPartialSum F n (2 * (s + 1)) := by
        intro s hs
        have hs2 := (Finset.mem_Ico.mp hs).2
        have hlt : 2 * s + 1 < n := by unfold lvHalf at hs2; omega
        have h := deriv_ratio_succ n D hD (2 * s) hlt
        simpa [Nat.mul_add] using h
      rw [Finset.sum_congr rfl hcongr,
        telescope_Ico (fun s => lvPartialSum F n (2 * s)) k (lvHalf n) hk2, h2m]
    rw [hsum]
    simp only [smul_eq_mul]
    ring

private lemma deriv_lvReverse {F : Type*} [Field F] (n : ℕ) (_hn : 2 ≤ n)
    (D : Derivation F (LVFunctionField F n) (LVFunctionField F n))
    (hD : ∀ i : Fin n, D (lvCoord F n i.val) = lvCoord F n i.val *
      (lvPartialSum F n n - lvPartialSum F n (i.val + 1) - lvPartialSum F n i.val))
    (k : ℕ) (hk1 : (if n % 2 = 1 then 2 else 1) ≤ k) (hk2 : k < lvHalf n) :
    D (lvReverse F n k) = 0 := by
  unfold lvReverse
  have hle : 2 * (lvHalf n - k) ≤ n := by
    unfold lvHalf at hk2 ⊢
    split_ifs at hk1 <;> omega
  rw [D.leibniz, map_sub, deriv_lvPartialSum n D hD n (le_refl n),
    deriv_lvPartialSum n D hD (2 * (lvHalf n - k)) hle]
  have hprod_ne : ∀ s ∈ Finset.range (lvHalf n - k),
      lvCoord F n (2 * s) / lvCoord F n (2 * s + 1) ≠ 0 := by
    intro s hs
    have hs' := Finset.mem_range.mp hs
    exact div_ne_zero (lvCoord_ne_zero n (2 * s) (by omega))
      (lvCoord_ne_zero n (2 * s + 1) (by omega))
  rw [deriv_prod_eq D _ _ hprod_ne]
  have hsum : ∑ s ∈ Finset.range (lvHalf n - k),
      D (lvCoord F n (2 * s) / lvCoord F n (2 * s + 1)) /
        (lvCoord F n (2 * s) / lvCoord F n (2 * s + 1)) =
      lvPartialSum F n (2 * (lvHalf n - k)) := by
    have hcongr : ∀ s ∈ Finset.range (lvHalf n - k),
        D (lvCoord F n (2 * s) / lvCoord F n (2 * s + 1)) /
          (lvCoord F n (2 * s) / lvCoord F n (2 * s + 1)) =
        lvPartialSum F n (2 * (s + 1)) - lvPartialSum F n (2 * s) := by
      intro s hs
      have hs' := Finset.mem_range.mp hs
      have h := deriv_ratio_pred n D hD (2 * s) (by omega)
      simpa [Nat.mul_add] using h
    rw [Finset.sum_congr rfl hcongr,
      telescope_range (fun s => lvPartialSum F n (2 * s)) (lvHalf n - k)]
    simp [lvPartialSum]
  rw [hsum]
  simp only [smul_eq_mul]
  ring

private def kerIntermediateField {F K : Type*} [Field F] [Field K] [Algebra F K]
    (D : Derivation F K K) : IntermediateField F K where
  carrier := { g | D g = 0 }
  mul_mem' {a b} ha hb := by
    show D (a * b) = 0
    rw [D.leibniz, ha, hb]; simp
  one_mem' := by show D 1 = 0; simp
  add_mem' {a b} ha hb := by
    show D (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  zero_mem' := by show D 0 = 0; simp
  algebraMap_mem' c := by
    show D (algebraMap F K c) = 0
    exact D.map_algebraMap c
  inv_mem' {a} ha := by
    show D a⁻¹ = 0
    by_cases h0 : a = 0
    · subst h0; simp
    · rw [deriv_inv_eq D a h0, ha]; simp

private lemma adjoin_le_ker {F : Type*} [Field F] (n : ℕ) (hn : 2 ≤ n)
    (D : Derivation F (LVFunctionField F n) (LVFunctionField F n))
    (hD : ∀ i : Fin n, D (lvCoord F n i.val) = lvCoord F n i.val *
      (lvPartialSum F n n - lvPartialSum F n (i.val + 1) - lvPartialSum F n i.val)) :
    IntermediateField.adjoin F (lvIntegralGenerators F n) ≤ kerIntermediateField D := by
  rw [IntermediateField.adjoin_le_iff]
  rintro g (⟨k, hk1, hk2, rfl⟩ | ⟨k, hk1, hk2, rfl⟩)
  · exact deriv_lvForward n hn D hD k hk1 hk2
  · exact deriv_lvReverse n hn D hD k hk1 hk2

private lemma deriv_aeval {F K : Type*} [Field F] [Field K] [Algebra F K]
    (L : IntermediateField F K) (D : Derivation F K K)
    (hL : ∀ x ∈ L, D x = 0) (t : K) (p : Polynomial L) :
    D (Polynomial.aeval t p) = Polynomial.aeval t p.derivative * D t := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, map_add, map_add, ihp, ihq, add_mul]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial]
    rw [D.leibniz]
    have hDc : D (algebraMap L K c) = 0 := hL c.val c.property
    rw [hDc]
    simp only [smul_eq_mul, mul_zero, add_zero]
    have hpow : D (t ^ k) = (k : K) * t ^ (k - 1) * D t := by
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, D.leibniz, ihm]
        simp only [smul_eq_mul, Nat.add_sub_cancel]
        cases m with
        | zero => simp
        | succ m' =>
          push_cast
          have h1 : t ^ (m' + 1) = t ^ m' * t := pow_succ t m'
          rw [h1]
          ring
    rw [hpow]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      change c.val * ((↑(m + 1) : K) * t ^ m * D t) =
        (((c * ↑(m + 1) : L) : K) * t ^ m) * D t
      push_cast
      ring

private lemma transcendental_of_deriv_ne_zero {F K : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]
    (L : IntermediateField F K) (D : Derivation F K K)
    (hL : ∀ x ∈ L, D x = 0) (t : K) (hDt : D t ≠ 0) :
    ∀ p : Polynomial L, p ≠ 0 → Polynomial.aeval t p ≠ 0 := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  intro p
  induction hdeg : p.natDegree using Nat.strong_induction_on generalizing p with
  | h d ih =>
    intro hp0 hval
    by_cases hd0 : d = 0
    · rw [hd0] at hdeg
      have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      have hc0 : p.coeff 0 ≠ 0 := by
        intro hc
        rw [hpC, hc, map_zero] at hp0
        exact hp0 rfl
      rw [hpC, Polynomial.aeval_C] at hval
      exact hc0 (Subtype.ext hval)
    · have hpdeg_ne : p.natDegree ≠ 0 := by omega
      have hderiv_ne : p.derivative ≠ 0 := by
        intro hd
        have hlc := congrArg (fun q : Polynomial L => q.coeff (p.natDegree - 1)) hd
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hlc
        have h1 : p.natDegree - 1 + 1 = p.natDegree := by omega
        have hnat' : ((p.natDegree - 1 : ℕ) : L) + 1 = (p.natDegree : L) := by exact_mod_cast h1
        rw [h1, hnat'] at hlc
        have hlead : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
        have hnat : ((p.natDegree : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr hpdeg_ne
        exact mul_ne_zero hlead hnat hlc
      have hlt : p.derivative.natDegree < d := by
        rw [← hdeg]
        exact Polynomial.natDegree_derivative_lt hpdeg_ne
      have hdval : Polynomial.aeval t p.derivative = 0 := by
        have h0 := congrArg D hval
        rw [map_zero, deriv_aeval L D hL t p] at h0
        exact (mul_eq_zero.mp h0).resolve_right hDt
      exact ih p.derivative.natDegree hlt p.derivative rfl hderiv_ne hdval

private lemma mem_adjoin_simple_iff_ratio {F K : Type*} [Field F] [Field K] [Algebra F K]
    (L : IntermediateField F K) (t : K)
    (htr : ∀ p : Polynomial L, p ≠ 0 → Polynomial.aeval t p ≠ 0) (g : K)
    (hg : g ∈ IntermediateField.adjoin L ({t} : Set K)) :
    ∃ p q : Polynomial L, q ≠ 0 ∧ g = Polynomial.aeval t p / Polynomial.aeval t q := by
  let R : IntermediateField L K :=
    { carrier := { x | ∃ p q : Polynomial L, q ≠ 0 ∧ x = Polynomial.aeval t p / Polynomial.aeval t q }
      mul_mem' := by
        rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
        refine ⟨p1 * p2, q1 * q2, mul_ne_zero hq1 hq2, ?_⟩
        rw [map_mul, map_mul, div_mul_div_comm]
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
        refine ⟨p1 * q2 + p2 * q1, q1 * q2, mul_ne_zero hq1 hq2, ?_⟩
        have h1 : Polynomial.aeval t q1 ≠ 0 := htr q1 hq1
        have h2 : Polynomial.aeval t q2 ≠ 0 := htr q2 hq2
        rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ h1 h2]; ring
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : p = 0
        · subst hp; exact ⟨0, 1, one_ne_zero, by simp⟩
        · exact ⟨q, p, hp, by simp [inv_div]⟩ }
  have hle : IntermediateField.adjoin L ({t} : Set K) ≤ R := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x rfl
    exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
  exact hle hg

private lemma mem_of_deriv_eq_zero_of_mem_adjoin {F K : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]
    (L : IntermediateField F K) (D : Derivation F K K)
    (hL : ∀ x ∈ L, D x = 0) (t : K) (hDt : D t ≠ 0)
    (g : K) (hgM : g ∈ IntermediateField.adjoin L ({t} : Set K)) (hDg : D g = 0) :
    g ∈ L := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have htr := transcendental_of_deriv_ne_zero L D hL t hDt
  rcases mem_adjoin_simple_iff_ratio L t htr g hgM with ⟨p0, q0, hq0, rfl⟩
  let d := EuclideanDomain.gcd p0 q0
  have hd0 : d ≠ 0 := by
    intro hd
    exact hq0 ((EuclideanDomain.gcd_eq_zero_iff.mp hd).2)
  rcases EuclideanDomain.gcd_dvd_left p0 q0 with ⟨p, hp⟩
  rcases EuclideanDomain.gcd_dvd_right p0 q0 with ⟨q, hq⟩
  have hp' : p0 = d * p := hp
  have hq' : q0 = d * q := hq
  have hqne : q ≠ 0 := by
    intro hq0'
    rw [hq0', mul_zero] at hq'
    exact hq0 hq'
  have hcop : IsCoprime p q := by
    let a := EuclideanDomain.gcdA p0 q0
    let b := EuclideanDomain.gcdB p0 q0
    have h1 : d = p0 * a + q0 * b := EuclideanDomain.gcd_eq_gcd_ab p0 q0
    rw [hp', hq'] at h1
    refine ⟨a, b, ?_⟩
    have hmul : d * (a * p + b * q) = d * 1 := by
      calc d * (a * p + b * q) = d * p * a + d * q * b := by ring
        _ = d := h1.symm
        _ = d * 1 := (mul_one d).symm
    exact mul_left_cancel₀ hd0 hmul
  have hg_eq : Polynomial.aeval t p0 / Polynomial.aeval t q0 =
      Polynomial.aeval t p / Polynomial.aeval t q := by
    rw [hp', hq', map_mul, map_mul]
    exact mul_div_mul_left _ _ (htr d hd0)
  rw [hg_eq] at hDg ⊢
  have hqt : Polynomial.aeval t q ≠ 0 := htr q hqne
  rw [deriv_div_eq D _ _ hqt, deriv_aeval L D hL t p, deriv_aeval L D hL t q] at hDg
  have hnum : (Polynomial.aeval t p.derivative * D t * Polynomial.aeval t q -
      Polynomial.aeval t p * (Polynomial.aeval t q.derivative * D t)) = 0 :=
    (div_eq_zero_iff.mp hDg).resolve_right (pow_ne_zero 2 hqt)
  have hfac : Polynomial.aeval t (p.derivative * q - p * q.derivative) * D t = 0 := by
    rw [map_sub, map_mul, map_mul]
    linear_combination hnum
  have hzero : p.derivative * q - p * q.derivative = 0 := by
    by_contra hne
    exact htr _ hne ((mul_eq_zero.mp hfac).resolve_right hDt)
  have hrel : p.derivative * q = p * q.derivative := sub_eq_zero.mp hzero
  have hqdvd : q ∣ q.derivative := by
    have hdvd : q ∣ p * q.derivative := ⟨p.derivative, by rw [← hrel, mul_comm]⟩
    exact hcop.symm.dvd_of_dvd_mul_left hdvd
  have hqdeg : q.natDegree = 0 := by
    by_contra hqpos
    have hqderiv_ne : q.derivative ≠ 0 := by
      intro hd
      have hlc := congrArg (fun r : Polynomial L => r.coeff (q.natDegree - 1)) hd
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hlc
      have h1 : q.natDegree - 1 + 1 = q.natDegree := by omega
      have hnat' : ((q.natDegree - 1 : ℕ) : L) + 1 = (q.natDegree : L) := by exact_mod_cast h1
      rw [h1, hnat'] at hlc
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hqne)
        (Nat.cast_ne_zero.mpr hqpos) hlc
    have hle := Polynomial.natDegree_le_of_dvd hqdvd hqderiv_ne
    have hlt := Polynomial.natDegree_derivative_lt hqpos
    omega
  have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
  have hqderiv0 : q.derivative = 0 := by rw [hqC, Polynomial.derivative_C]
  rw [hqderiv0, mul_zero] at hrel
  have hpderiv0 : p.derivative = 0 := (mul_eq_zero.mp hrel).resolve_right hqne
  have hpdeg : p.natDegree = 0 := by
    by_contra hppos
    have hpne : p ≠ 0 := by intro h; rw [h] at hppos; exact hppos rfl
    have hlc := congrArg (fun r : Polynomial L => r.coeff (p.natDegree - 1)) hpderiv0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hlc
    have h1 : p.natDegree - 1 + 1 = p.natDegree := by omega
    have hnat' : ((p.natDegree - 1 : ℕ) : L) + 1 = (p.natDegree : L) := by exact_mod_cast h1
    rw [h1, hnat'] at hlc
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hpne)
      (Nat.cast_ne_zero.mpr hppos) hlc
  have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hpdeg
  rw [hpC, hqC, Polynomial.aeval_C, Polynomial.aeval_C]
  exact L.div_mem (p.coeff 0).property (q.coeff 0).property

private lemma eq_top_of_coords_mem {F : Type*} [Field F] (n : ℕ)
    (M : IntermediateField F (LVFunctionField F n))
    (hcoords : ∀ i : ℕ, i < n → lvCoord F n i ∈ M) :
    M = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rcases IsFractionRing.div_surjective (A := MvPolynomial (Fin n) F) g with ⟨P, Q, _, rfl⟩
  have hmem : ∀ R : MvPolynomial (Fin n) F,
      algebraMap (MvPolynomial (Fin n) F) (LVFunctionField F n) R ∈ M := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a =>
      have : algebraMap (MvPolynomial (Fin n) F) (LVFunctionField F n) (MvPolynomial.C a) =
          algebraMap F (LVFunctionField F n) a := rfl
      rw [this]
      exact M.algebraMap_mem a
    | add p q ihp ihq =>
      rw [map_add]; exact M.add_mem ihp ihq
    | mul_X p i ihp =>
      rw [map_mul]
      refine M.mul_mem ihp ?_
      have := hcoords i.val i.isLt
      rwa [lvCoord_eq n i.val i.isLt] at this
  exact M.div_mem (hmem P) (hmem Q)

private lemma mem_pair_of_sum_ratio {F K : Type*} [Field F] [Field K] [Algebra F K]
    (M : IntermediateField F K) (a b : K) (ha : a ≠ 0) (hab : a + b ≠ 0)
    (hsum : a + b ∈ M) (hratio : b / a ∈ M) :
    a ∈ M ∧ b ∈ M := by
  have hden : 1 + b / a ≠ 0 := by
    intro h
    have : (a + b) / a = 0 := by
      calc (a + b) / a = 1 + b / a := by field_simp [ha]
        _ = 0 := h
    exact hab ((div_eq_zero_iff.mp this).resolve_right ha)
  have haM : a ∈ M := by
    have heq : a = (a + b) / (1 + b / a) := by field_simp [ha, hden]
    rw [heq]
    exact M.div_mem hsum (M.add_mem M.one_mem hratio)
  have hbM : b ∈ M := by
    have heq : b = (a + b) - a := by ring
    rw [heq]
    exact M.sub_mem hsum haM
  exact ⟨haM, hbM⟩

private lemma lvForward_mem {F : Type*} [Field F] (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ lvHalf n) :
    lvForward F n k ∈ IntermediateField.adjoin F (lvIntegralGenerators F n) :=
  IntermediateField.subset_adjoin F _ (Or.inl ⟨k, hk1, hk2, rfl⟩)

private lemma lvReverse_mem {F : Type*} [Field F] (n k : ℕ)
    (hk1 : (if n % 2 = 1 then 2 else 1) ≤ k) (hk2 : k < lvHalf n) :
    lvReverse F n k ∈ IntermediateField.adjoin F (lvIntegralGenerators F n) :=
  IntermediateField.subset_adjoin F _ (Or.inr ⟨k, hk1, hk2, rfl⟩)

private lemma prod_Ico_split {K : Type*} [CommMonoid K] (f : ℕ → K) (k m : ℕ) (hkm : k < m) :
    ∏ s ∈ Finset.Ico k m, f s = f k * ∏ s ∈ Finset.Ico (k + 1) m, f s := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_Ico.mpr ⟨le_refl k, hkm⟩)]
  congr 1
  apply Finset.prod_congr
  · ext s; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
  · intro _ _; rfl

private lemma lvForward_ratio_even {F : Type*} [Field F] (n k : ℕ) (heven : ¬ n % 2 = 1)
    (_hk1 : 1 ≤ k) (hk2 : k < lvHalf n) :
    lvForward F n k / lvForward F n (k + 1) =
      (lvPartialSum F n (2 * k) / lvPartialSum F n (2 * (k + 1))) *
        (lvCoord F n (2 * k + 1) / lvCoord F n (2 * k)) := by
  unfold lvForward
  simp only [heven, ↓reduceIte]
  rw [prod_Ico_split (fun s => lvCoord F n (2 * s + 1) / lvCoord F n (2 * s)) k (lvHalf n) hk2]
  have hne : ∏ s ∈ Finset.Ico (k + 1) (lvHalf n), lvCoord F n (2 * s + 1) / lvCoord F n (2 * s) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro s hs
    have hs2 := (Finset.mem_Ico.mp hs).2
    exact div_ne_zero (lvCoord_ne_zero n (2 * s + 1) (by unfold lvHalf at hs2; omega))
      (lvCoord_ne_zero n (2 * s) (by unfold lvHalf at hs2; omega))
  field_simp [hne]

private lemma lvForward_ratio_odd {F : Type*} [Field F] (n k : ℕ) (hodd : n % 2 = 1)
    (hk1 : 1 ≤ k) (hk2 : k < lvHalf n) :
    lvForward F n k / lvForward F n (k + 1) =
      (lvPartialSum F n (2 * k - 1) / lvPartialSum F n (2 * (k + 1) - 1)) *
        (lvCoord F n (2 * k) / lvCoord F n (2 * k - 1)) := by
  unfold lvForward
  simp only [hodd, ↓reduceIte]
  rw [prod_Ico_split (fun s => lvCoord F n (2 * s) / lvCoord F n (2 * s - 1)) k (lvHalf n) hk2]
  have hne : ∏ s ∈ Finset.Ico (k + 1) (lvHalf n), lvCoord F n (2 * s) / lvCoord F n (2 * s - 1) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro s hs
    have hs1 := (Finset.mem_Ico.mp hs).1
    have hs2 := (Finset.mem_Ico.mp hs).2
    exact div_ne_zero (lvCoord_ne_zero n (2 * s) (by unfold lvHalf at hs2; omega))
      (lvCoord_ne_zero n (2 * s - 1) (by unfold lvHalf at hs2; omega))
  field_simp [hne]

private lemma lvReverse_ratio {F : Type*} [Field F] (n r : ℕ)
    (_hr1 : 1 ≤ r) (hr2 : r + 1 < lvHalf n) :
    lvReverse F n (lvHalf n - (r + 1)) / lvReverse F n (lvHalf n - r) =
      ((lvPartialSum F n n - lvPartialSum F n (2 * (r + 1))) /
        (lvPartialSum F n n - lvPartialSum F n (2 * r))) *
        (lvCoord F n (2 * r) / lvCoord F n (2 * r + 1)) := by
  unfold lvReverse
  have h1 : lvHalf n - (lvHalf n - (r + 1)) = r + 1 := by omega
  have h2 : lvHalf n - (lvHalf n - r) = r := by omega
  rw [h1, h2, Finset.prod_range_succ]
  have hne : ∏ s ∈ Finset.range r, lvCoord F n (2 * s) / lvCoord F n (2 * s + 1) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro s hs
    have hs' := Finset.mem_range.mp hs
    exact div_ne_zero (lvCoord_ne_zero n (2 * s) (by unfold lvHalf at hr2; omega))
      (lvCoord_ne_zero n (2 * s + 1) (by unfold lvHalf at hr2; omega))
  field_simp [hne]

private lemma adjoin_eq_top_even {F : Type*} [Field F] (n : ℕ) (hn : 4 ≤ n) (heven : ¬ n % 2 = 1) :
    IntermediateField.adjoin (IntermediateField.adjoin F (lvIntegralGenerators F n))
      ({lvPartialSum F n 2} : Set (LVFunctionField F n)) = ⊤ := by
  let L := IntermediateField.adjoin F (lvIntegralGenerators F n)
  let M : IntermediateField F (LVFunctionField F n) :=
    (IntermediateField.adjoin L ({lvPartialSum F n 2} : Set (LVFunctionField F n))).restrictScalars F
  have hLM : ∀ x ∈ L, x ∈ M := fun x hx =>
    IntermediateField.algebraMap_mem (IntermediateField.adjoin L {lvPartialSum F n 2}) ⟨x, hx⟩
  have htM : lvPartialSum F n 2 ∈ M :=
    IntermediateField.subset_adjoin L _ (Set.mem_singleton _)
  have h2m : 2 * lvHalf n = n := by unfold lvHalf; omega
  have hm2 : 2 ≤ lvHalf n := by unfold lvHalf; omega
  have hSnM : lvPartialSum F n n ∈ M := by
    have hFm : lvForward F n (lvHalf n) = lvPartialSum F n n := by
      unfold lvForward; simp [heven, h2m]
    rw [← hFm]
    exact hLM _ (lvForward_mem n (lvHalf n) (by omega) (le_refl _))
  have hS2k : ∀ k : ℕ, 1 ≤ k → k ≤ lvHalf n → lvPartialSum F n (2 * k) ∈ M := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ r ih =>
      rcases eq_or_lt_of_le hk1 with h1 | hlt
      · have hr0 : r = 0 := by omega
        subst hr0
        simpa using htM
      · rcases eq_or_lt_of_le hk2 with heq | hrlt
        · rw [heq, h2m]; exact hSnM
        · have hr1 : 1 ≤ r := by omega
          have hSrM : lvPartialSum F n (2 * r) ∈ M := ih hr1 (by omega)
          have hFr : lvForward F n r / lvForward F n (r + 1) ∈ M :=
            M.div_mem (hLM _ (lvForward_mem n r hr1 (by omega)))
              (hLM _ (lvForward_mem n (r + 1) (by omega) (by omega)))
          have hGr : lvReverse F n (lvHalf n - (r + 1)) / lvReverse F n (lvHalf n - r) ∈ M :=
            M.div_mem (hLM _ (lvReverse_mem n (lvHalf n - (r + 1)) (by simp [heven]; omega) (by omega)))
              (hLM _ (lvReverse_mem n (lvHalf n - r) (by simp [heven]; omega) (by omega)))
          let c := (lvForward F n r / lvForward F n (r + 1)) *
            (lvReverse F n (lvHalf n - (r + 1)) / lvReverse F n (lvHalf n - r))
          have hcM : c ∈ M := M.mul_mem hFr hGr
          have hSr_ne : lvPartialSum F n (2 * r) ≠ 0 :=
            lvPartialSum_ne_zero n (2 * r) (by omega) (by omega)
          have hSr1_ne : lvPartialSum F n (2 * (r + 1)) ≠ 0 :=
            lvPartialSum_ne_zero n (2 * (r + 1)) (by omega) (by omega)
          have hsub_ne : lvPartialSum F n n - lvPartialSum F n (2 * r) ≠ 0 :=
            lvPartialSum_sub_ne_zero n (2 * r) n (by omega) (le_refl n)
          have hx0 : lvCoord F n (2 * r) ≠ 0 := lvCoord_ne_zero n (2 * r) (by omega)
          have hx1 : lvCoord F n (2 * r + 1) ≠ 0 := lvCoord_ne_zero n (2 * r + 1) (by omega)
          have hc_eq : c = (lvPartialSum F n (2 * r) / (lvPartialSum F n n - lvPartialSum F n (2 * r))) *
              ((lvPartialSum F n n - lvPartialSum F n (2 * (r + 1))) / lvPartialSum F n (2 * (r + 1))) := by
            dsimp only [c]
            rw [lvForward_ratio_even n r heven hr1 (by omega),
              lvReverse_ratio n r hr1 hrlt]
            field_simp [hSr_ne, hSr1_ne, hsub_ne, hx0, hx1]
          have hsolve : lvPartialSum F n (2 * (r + 1)) =
              lvPartialSum F n n / (1 + c * ((lvPartialSum F n n - lvPartialSum F n (2 * r)) /
                lvPartialSum F n (2 * r))) := by
            rw [hc_eq]
            have hSn_ne : lvPartialSum F n n ≠ 0 := lvPartialSum_ne_zero n n (by omega) (le_refl n)
            field_simp [hSr_ne, hSr1_ne, hsub_ne, hSn_ne]
            ring
          rw [hsolve]
          exact M.div_mem hSnM (M.add_mem M.one_mem (M.mul_mem hcM
            (M.div_mem (M.sub_mem hSnM hSrM) hSrM)))
  have hMtop : M = ⊤ := by
    apply eq_top_of_coords_mem
    intro i hi
    let r := i / 2
    have hr : r < lvHalf n := by omega
    have hsum_pair : lvCoord F n (2 * r) + lvCoord F n (2 * r + 1) ∈ M := by
      have heq : lvCoord F n (2 * r) + lvCoord F n (2 * r + 1) =
          lvPartialSum F n (2 * (r + 1)) - lvPartialSum F n (2 * r) := by
        unfold lvPartialSum
        have h1 : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
        rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
        ring
      rw [heq]
      refine M.sub_mem (hS2k (r + 1) (by omega) (by omega)) ?_
      by_cases hr0 : r = 0
      · rw [hr0]; simp [lvPartialSum]
      · exact hS2k r (by omega) (by omega)
    have hratio_pair : lvCoord F n (2 * r + 1) / lvCoord F n (2 * r) ∈ M := by
      by_cases hr0 : r = 0
      · rw [hr0]
        have hGm : lvReverse F n (lvHalf n - 1) =
            (lvPartialSum F n n - lvPartialSum F n 2) * (lvCoord F n 0 / lvCoord F n 1) := by
          unfold lvReverse
          have h1 : lvHalf n - (lvHalf n - 1) = 1 := by omega
          rw [h1]; simp
        have hsub_ne : lvPartialSum F n n - lvPartialSum F n 2 ≠ 0 :=
          lvPartialSum_sub_ne_zero n 2 n (by omega) (le_refl n)
        have hinv : lvCoord F n 0 / lvCoord F n 1 ∈ M := by
          have : lvCoord F n 0 / lvCoord F n 1 =
              lvReverse F n (lvHalf n - 1) / (lvPartialSum F n n - lvPartialSum F n 2) := by
            rw [hGm]; field_simp [hsub_ne]
          rw [this]
          exact M.div_mem (hLM _ (lvReverse_mem n (lvHalf n - 1) (by simp [heven]; omega) (by omega)))
            (M.sub_mem hSnM htM)
        have : lvCoord F n 1 / lvCoord F n 0 = (lvCoord F n 0 / lvCoord F n 1)⁻¹ := by
          rw [inv_div]
        rw [this]; exact M.inv_mem hinv
      · have hFr : lvForward F n r / lvForward F n (r + 1) ∈ M :=
          M.div_mem (hLM _ (lvForward_mem n r (by omega) (by omega)))
            (hLM _ (lvForward_mem n (r + 1) (by omega) (by omega)))
        have hSr_ne : lvPartialSum F n (2 * r) ≠ 0 :=
          lvPartialSum_ne_zero n (2 * r) (by omega) (by omega)
        have hSr1_ne : lvPartialSum F n (2 * (r + 1)) ≠ 0 :=
          lvPartialSum_ne_zero n (2 * (r + 1)) (by omega) (by omega)
        have heq : lvCoord F n (2 * r + 1) / lvCoord F n (2 * r) =
            (lvForward F n r / lvForward F n (r + 1)) *
              (lvPartialSum F n (2 * (r + 1)) / lvPartialSum F n (2 * r)) := by
          rw [lvForward_ratio_even n r heven (by omega) hr]
          field_simp [hSr_ne, hSr1_ne]
        rw [heq]
        exact M.mul_mem hFr (M.div_mem (hS2k (r + 1) (by omega) (by omega)) (hS2k r (by omega) (by omega)))
    have hsum_ne : lvCoord F n (2 * r) + lvCoord F n (2 * r + 1) ≠ 0 := by
      have heq : lvCoord F n (2 * r) + lvCoord F n (2 * r + 1) =
          lvPartialSum F n (2 * (r + 1)) - lvPartialSum F n (2 * r) := by
        unfold lvPartialSum
        have h1 : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
        rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
        ring
      rw [heq]
      exact lvPartialSum_sub_ne_zero n (2 * r) (2 * (r + 1)) (by omega) (by omega)
    have hpair := mem_pair_of_sum_ratio M (lvCoord F n (2 * r)) (lvCoord F n (2 * r + 1))
      (lvCoord_ne_zero n (2 * r) (by omega)) hsum_ne hsum_pair hratio_pair
    by_cases himod : i % 2 = 0
    · have : i = 2 * r := by omega
      rw [this]; exact hpair.1
    · have : i = 2 * r + 1 := by omega
      rw [this]; exact hpair.2
  rw [eq_top_iff]
  intro x _
  have : x ∈ M := by rw [hMtop]; trivial
  exact this

private lemma adjoin_eq_top_odd {F : Type*} [Field F] (n : ℕ) (hn : 5 ≤ n) (hodd : n % 2 = 1) :
    IntermediateField.adjoin (IntermediateField.adjoin F (lvIntegralGenerators F n))
      ({lvPartialSum F n 2} : Set (LVFunctionField F n)) = ⊤ := by
  let L := IntermediateField.adjoin F (lvIntegralGenerators F n)
  let M : IntermediateField F (LVFunctionField F n) :=
    (IntermediateField.adjoin L ({lvPartialSum F n 2} : Set (LVFunctionField F n))).restrictScalars F
  have hLM : ∀ x ∈ L, x ∈ M := fun x hx =>
    IntermediateField.algebraMap_mem (IntermediateField.adjoin L {lvPartialSum F n 2}) ⟨x, hx⟩
  have htM : lvPartialSum F n 2 ∈ M :=
    IntermediateField.subset_adjoin L _ (Set.mem_singleton _)
  have h2m : 2 * lvHalf n - 1 = n := by unfold lvHalf; omega
  have hm3 : 3 ≤ lvHalf n := by unfold lvHalf; omega
  have hSnM : lvPartialSum F n n ∈ M := by
    have hFm : lvForward F n (lvHalf n) = lvPartialSum F n n := by
      unfold lvForward; simp [hodd, h2m]
    rw [← hFm]
    exact hLM _ (lvForward_mem n (lvHalf n) (by omega) (le_refl _))
  have hx01 : lvCoord F n 0 ∈ M ∧ lvCoord F n 1 ∈ M := by
    have hGm : lvReverse F n (lvHalf n - 1) =
        (lvPartialSum F n n - lvPartialSum F n 2) * (lvCoord F n 0 / lvCoord F n 1) := by
      unfold lvReverse
      have h1 : lvHalf n - (lvHalf n - 1) = 1 := by omega
      rw [h1]; simp
    have hsub_ne : lvPartialSum F n n - lvPartialSum F n 2 ≠ 0 :=
      lvPartialSum_sub_ne_zero n 2 n (by omega) (le_refl n)
    have hinv : lvCoord F n 0 / lvCoord F n 1 ∈ M := by
      have : lvCoord F n 0 / lvCoord F n 1 =
          lvReverse F n (lvHalf n - 1) / (lvPartialSum F n n - lvPartialSum F n 2) := by
        rw [hGm]; field_simp [hsub_ne]
      rw [this]
      exact M.div_mem (hLM _ (lvReverse_mem n (lvHalf n - 1) (by simp [hodd]; omega) (by omega)))
        (M.sub_mem hSnM htM)
    have hratio : lvCoord F n 1 / lvCoord F n 0 ∈ M := by
      have : lvCoord F n 1 / lvCoord F n 0 = (lvCoord F n 0 / lvCoord F n 1)⁻¹ := by rw [inv_div]
      rw [this]; exact M.inv_mem hinv
    have hsum : lvCoord F n 0 + lvCoord F n 1 = lvPartialSum F n 2 := by
      unfold lvPartialSum; simp [Finset.sum_range_succ]
    exact mem_pair_of_sum_ratio M (lvCoord F n 0) (lvCoord F n 1)
      (lvCoord_ne_zero n 0 (by omega)) (by rw [hsum]; exact lvPartialSum_ne_zero n 2 (by omega) (by omega))
      (by rw [hsum]; exact htM) hratio
  have hstep_even : ∀ r : ℕ, 1 ≤ r → r < lvHalf n →
      lvPartialSum F n (2 * r - 1) ∈ M → lvPartialSum F n (2 * r) ∈ M → lvCoord F n (2 * r - 1) ∈ M →
      lvCoord F n (2 * r) ∈ M := by
    intro r hr1 hr2 hS1 hS2 hx1
    have hFr : lvForward F n r / lvForward F n (r + 1) ∈ M :=
      M.div_mem (hLM _ (lvForward_mem n r hr1 (by omega)))
        (hLM _ (lvForward_mem n (r + 1) (by omega) (by omega)))
    let w := (lvForward F n r / lvForward F n (r + 1)) *
      (lvCoord F n (2 * r - 1) / lvPartialSum F n (2 * r - 1))
    have hwM : w ∈ M := M.mul_mem hFr (M.div_mem hx1 hS1)
    have hS1_ne : lvPartialSum F n (2 * r - 1) ≠ 0 :=
      lvPartialSum_ne_zero n (2 * r - 1) (by omega) (by omega)
    have hS2_ne : lvPartialSum F n (2 * r) ≠ 0 :=
      lvPartialSum_ne_zero n (2 * r) (by omega) (by omega)
    have hS3_eq : lvPartialSum F n (2 * (r + 1) - 1) = lvPartialSum F n (2 * r) + lvCoord F n (2 * r) := by
      unfold lvPartialSum
      have h1 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
      rw [h1, Finset.sum_range_succ]
    have hS3_ne : lvPartialSum F n (2 * (r + 1) - 1) ≠ 0 :=
      lvPartialSum_ne_zero n (2 * (r + 1) - 1) (by omega) (by omega)
    have hx1_ne : lvCoord F n (2 * r - 1) ≠ 0 := lvCoord_ne_zero n (2 * r - 1) (by omega)
    have hw_eq : w = lvCoord F n (2 * r) / (lvPartialSum F n (2 * r) + lvCoord F n (2 * r)) := by
      dsimp only [w]
      rw [lvForward_ratio_odd n r hodd hr1 hr2, hS3_eq]
      field_simp [hS1_ne, hx1_ne]
    have hx_eq : lvCoord F n (2 * r) = w * lvPartialSum F n (2 * r) / (1 - w) := by
      have hden : lvPartialSum F n (2 * r) + lvCoord F n (2 * r) ≠ 0 := by rwa [← hS3_eq]
      rw [hw_eq]
      field_simp [hden, hS2_ne]
      ring
    rw [hx_eq]
    exact M.div_mem (M.mul_mem hwM hS2) (M.sub_mem M.one_mem hwM)
  have hstep_odd : ∀ r : ℕ, 1 ≤ r → r + 2 < lvHalf n →
      lvPartialSum F n (2 * r) ∈ M → lvPartialSum F n (2 * r + 1) ∈ M → lvCoord F n (2 * r) ∈ M →
      lvCoord F n (2 * r + 1) ∈ M := by
    intro r hr1 hr2 hS2 hS3 hx2
    have hGr : lvReverse F n (lvHalf n - (r + 1)) / lvReverse F n (lvHalf n - r) ∈ M :=
      M.div_mem (hLM _ (lvReverse_mem n (lvHalf n - (r + 1)) (by simp [hodd]; omega) (by omega)))
        (hLM _ (lvReverse_mem n (lvHalf n - r) (by simp [hodd]; omega) (by omega)))
    let u := (lvReverse F n (lvHalf n - (r + 1)) / lvReverse F n (lvHalf n - r)) *
      ((lvPartialSum F n n - lvPartialSum F n (2 * r)) / lvCoord F n (2 * r))
    have huM : u ∈ M := M.mul_mem hGr (M.div_mem (M.sub_mem hSnM hS2) hx2)
    have hsub_ne : lvPartialSum F n n - lvPartialSum F n (2 * r) ≠ 0 :=
      lvPartialSum_sub_ne_zero n (2 * r) n (by unfold lvHalf at hr2; omega) (le_refl n)
    have hx2_ne : lvCoord F n (2 * r) ≠ 0 := lvCoord_ne_zero n (2 * r) (by unfold lvHalf at hr2; omega)
    have hx3_ne : lvCoord F n (2 * r + 1) ≠ 0 := lvCoord_ne_zero n (2 * r + 1) (by unfold lvHalf at hr2; omega)
    have hS4_eq : lvPartialSum F n (2 * (r + 1)) = lvPartialSum F n (2 * r + 1) + lvCoord F n (2 * r + 1) := by
      unfold lvPartialSum
      have h1 : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
      rw [h1, Finset.sum_range_succ]
    have hsub3_ne : lvPartialSum F n n - lvPartialSum F n (2 * r + 1) ≠ 0 :=
      lvPartialSum_sub_ne_zero n (2 * r + 1) n (by unfold lvHalf at hr2; omega) (le_refl n)
    have hu_eq : u = (lvPartialSum F n n - lvPartialSum F n (2 * r + 1) - lvCoord F n (2 * r + 1)) /
        lvCoord F n (2 * r + 1) := by
      dsimp only [u]
      rw [lvReverse_ratio n r hr1 (by omega), hS4_eq]
      field_simp [hsub_ne, hx2_ne, hx3_ne]
      ring
    have hx_eq : lvCoord F n (2 * r + 1) = (lvPartialSum F n n - lvPartialSum F n (2 * r + 1)) / (u + 1) := by
      rw [hu_eq]
      field_simp [hx3_ne, hsub3_ne]
      ring
    rw [hx_eq]
    exact M.div_mem (M.sub_mem hSnM hS3) (M.add_mem huM M.one_mem)
  have hprefix : ∀ j : ℕ, j < n - 2 → lvCoord F n j ∈ M := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have hS_prev : ∀ m ≤ j, lvPartialSum F n m ∈ M := by
        intro m hm
        unfold lvPartialSum
        apply M.sum_mem
        intro k hk
        exact ih k (lt_of_lt_of_le (Finset.mem_range.mp hk) hm) (lt_trans (lt_of_lt_of_le (Finset.mem_range.mp hk) hm) hj)
      by_cases hj0 : j = 0
      · subst hj0; exact hx01.1
      · by_cases hj1 : j = 1
        · subst hj1; exact hx01.2
        · by_cases hjmod : j % 2 = 0
          · have hjr : j = 2 * (j / 2) := by omega
            rw [hjr]
            exact hstep_even (j / 2) (by omega) (by unfold lvHalf; omega)
              (hS_prev (2 * (j / 2) - 1) (by omega)) (hS_prev (2 * (j / 2)) (by omega))
              (ih (2 * (j / 2) - 1) (by omega) (by omega))
          · have hjr : j = 2 * (j / 2) + 1 := by omega
            rw [hjr]
            exact hstep_odd (j / 2) (by omega) (by unfold lvHalf; omega)
              (hS_prev (2 * (j / 2)) (by omega)) (hS_prev (2 * (j / 2) + 1) (by omega))
              (ih (2 * (j / 2)) (by omega) (by omega))
  have hSn2M : lvPartialSum F n (n - 2) ∈ M := by
    unfold lvPartialSum
    apply M.sum_mem
    intro k hk
    exact hprefix k (Finset.mem_range.mp hk)
  have hlast : lvCoord F n (n - 2) ∈ M ∧ lvCoord F n (n - 1) ∈ M := by
    have hFm1 : lvForward F n (lvHalf n - 1) =
        lvPartialSum F n (n - 2) * (lvCoord F n (n - 1) / lvCoord F n (n - 2)) := by
      unfold lvForward
      simp only [hodd, ↓reduceIte]
      have h1 : 2 * (lvHalf n - 1) - 1 = n - 2 := by unfold lvHalf; omega
      have h2 : Finset.Ico (lvHalf n - 1) (lvHalf n) = {lvHalf n - 1} := by
        ext s; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      have h3 : 2 * (lvHalf n - 1) = n - 1 := by unfold lvHalf; omega
      rw [h2, Finset.prod_singleton, h1, h3]
    have hSn2_ne : lvPartialSum F n (n - 2) ≠ 0 :=
      lvPartialSum_ne_zero n (n - 2) (by omega) (by omega)
    have hratio : lvCoord F n (n - 1) / lvCoord F n (n - 2) ∈ M := by
      have : lvCoord F n (n - 1) / lvCoord F n (n - 2) =
          lvForward F n (lvHalf n - 1) / lvPartialSum F n (n - 2) := by
        rw [hFm1]; field_simp [hSn2_ne]
      rw [this]
      exact M.div_mem (hLM _ (lvForward_mem n (lvHalf n - 1) (by omega) (by omega))) hSn2M
    have hsum_eq : lvCoord F n (n - 2) + lvCoord F n (n - 1) =
        lvPartialSum F n n - lvPartialSum F n (n - 2) := by
      unfold lvPartialSum
      have hr : Finset.range n = Finset.range (n - 2 + 1 + 1) := congrArg Finset.range (by omega)
      have h2 : n - 2 + 1 = n - 1 := by omega
      rw [hr, Finset.sum_range_succ, Finset.sum_range_succ, h2]
      ring
    have hsum_ne : lvCoord F n (n - 2) + lvCoord F n (n - 1) ≠ 0 := by
      rw [hsum_eq]; exact lvPartialSum_sub_ne_zero n (n - 2) n (by omega) (le_refl n)
    exact mem_pair_of_sum_ratio M (lvCoord F n (n - 2)) (lvCoord F n (n - 1))
      (lvCoord_ne_zero n (n - 2) (by omega)) hsum_ne (by rw [hsum_eq]; exact M.sub_mem hSnM hSn2M) hratio
  have hMtop : M = ⊤ := by
    apply eq_top_of_coords_mem
    intro i hi
    by_cases h1 : i < n - 2
    · exact hprefix i h1
    · by_cases h2 : i = n - 2
      · rw [h2]; exact hlast.1
      · have h3 : i = n - 1 := by omega
        rw [h3]; exact hlast.2
  rw [eq_top_iff]
  intro x _
  have : x ∈ M := by rw [hMtop]; trivial
  exact this


private lemma no_square_quad {R : Type*} [Field R] [CharZero R]
    (f1 f2 c : R) (hc : c ≠ 0) (hf1 : f1 ≠ 0) (hf12 : f1 + f2 ≠ 0)
    (p q : Polynomial R) (hqne : q ≠ 0) (hcop : IsCoprime p q)
    (hpoly_eq : p ^ 2 * ((Polynomial.C f2 - Polynomial.X) ^ 2 - Polynomial.C (4 * f1) * Polynomial.X) =
      Polynomial.C c * q ^ 2) : False := by
  let Qp : Polynomial R := (Polynomial.C f2 - Polynomial.X) ^ 2 - Polynomial.C (4 * f1) * Polynomial.X
  have hQp_expand : Qp = Polynomial.X ^ 2 + Polynomial.C (-2 * f2 - 4 * f1) * Polynomial.X + Polynomial.C (f2 ^ 2) := by
    dsimp only [Qp]
    simp only [sub_sq, map_pow, map_sub, map_mul, map_neg, map_ofNat]
    ring
  have hQp_deg : Qp.natDegree = 2 := by
    rw [hQp_expand, Polynomial.natDegree_add_C]
    have hlt : (Polynomial.C (-2 * f2 - 4 * f1) * Polynomial.X).natDegree < (Polynomial.X ^ 2 : Polynomial R).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      calc (Polynomial.C (-2 * f2 - 4 * f1) * Polynomial.X).natDegree
          ≤ (Polynomial.C (-2 * f2 - 4 * f1)).natDegree + (Polynomial.X : Polynomial R).natDegree :=
            Polynomial.natDegree_mul_le
        _ = 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add]
        _ < 2 := by omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hQp_ne : Qp ≠ 0 := by intro h; rw [h] at hQp_deg; simp at hQp_deg
  have hq2_dvd_Q : q ^ 2 ∣ Qp := by
    have hdvd : q ^ 2 ∣ p ^ 2 * Qp := ⟨Polynomial.C c, by rw [hpoly_eq, mul_comm]⟩
    exact (hcop.symm.pow).dvd_of_dvd_mul_left hdvd
  have hqdeg_le : 2 * q.natDegree ≤ 2 := by
    have h1 := Polynomial.natDegree_le_of_dvd hq2_dvd_Q hQp_ne
    rw [Polynomial.natDegree_pow, hQp_deg] at h1
    exact h1
  have hqdeg1 : q.natDegree = 1 := by
    by_contra hne1
    have hqdeg0 : q.natDegree = 0 := by omega
    have hpne : p ≠ 0 := by
      intro hp0; rw [hp0, zero_pow two_ne_zero, zero_mul] at hpoly_eq
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero 2 hqne) hpoly_eq.symm
    have hLHS := congrArg Polynomial.natDegree hpoly_eq
    change (p ^ 2 * Qp).natDegree = (Polynomial.C c * q ^ 2).natDegree at hLHS
    rw [Polynomial.natDegree_mul (pow_ne_zero 2 hpne) hQp_ne,
      Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero 2 hqne),
      Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_C,
      hQp_deg, hqdeg0] at hLHS
    omega
  rcases hq2_dvd_Q with ⟨uPoly, huPoly⟩
  have hq_lin : q = Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hqdeg1)
  have hq1_ne : q.coeff 1 ≠ 0 := by
    have := Polynomial.leadingCoeff_ne_zero.mpr hqne
    rwa [Polynomial.leadingCoeff, hqdeg1] at this
  let r : R := -(q.coeff 0) / (q.coeff 1)
  have hqr : q.eval r = 0 := by
    rw [hq_lin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C]
    dsimp [r]; field_simp [hq1_ne]; ring
  have hQpr : Qp.eval r = 0 := by
    rw [huPoly, Polynomial.eval_mul, Polynomial.eval_pow, hqr]; simp
  have hQp'r : Qp.derivative.eval r = 0 := by
    rw [huPoly, Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, hqr]
  have hQp'_eq : Qp.derivative = Polynomial.C 2 * Polynomial.X + Polynomial.C (-2 * f2 - 4 * f1) := by
    rw [hQp_expand]
    simp [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]
  have hr_eq : r = f2 + 2 * f1 := by
    rw [hQp'_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C] at hQp'r
    have : (2 : R) * (r - (f2 + 2 * f1)) = 0 := by linear_combination hQp'r
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left two_ne_zero)
  rw [hr_eq] at hQpr
  have hval0 : -4 * f1 * (f1 + f2) = 0 := by
    dsimp only [Qp] at hQpr
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] at hQpr
    linear_combination hQpr
  have h4ne : (-4 : R) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero h4ne hf1) hf12 hval0


private lemma lv3_sum_ne_zero {F : Type*} [Field F] [CharZero F] :
    lvCoord F 3 0 * (lvCoord F 3 2 / lvCoord F 3 1) +
      (lvCoord F 3 0 + lvCoord F 3 1 + lvCoord F 3 2) ≠ 0 := by
  have hx1_ne : lvCoord F 3 1 ≠ 0 := lvCoord_ne_zero 3 1 (by omega)
  intro h
  have hmul : lvCoord F 3 0 * lvCoord F 3 2 +
      lvCoord F 3 1 * (lvCoord F 3 0 + lvCoord F 3 1 + lvCoord F 3 2) = 0 := by
    have := congrArg (· * lvCoord F 3 1) h
    field_simp [hx1_ne] at this
    linear_combination this
  have halg : lvCoord F 3 0 * lvCoord F 3 2 +
      lvCoord F 3 1 * (lvCoord F 3 0 + lvCoord F 3 1 + lvCoord F 3 2) =
      algebraMap (MvPolynomial (Fin 3) F) (LVFunctionField F 3)
        (MvPolynomial.X 0 * MvPolynomial.X 2 +
          MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)) := by
    rw [lvCoord_eq 3 0 (by omega), lvCoord_eq 3 1 (by omega), lvCoord_eq 3 2 (by omega)]
    simp only [map_add, map_mul]
    rfl
  rw [halg] at hmul
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 3) F) (LVFunctionField F 3)
  have hp0 : (MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) : MvPolynomial (Fin 3) F) = 0 := hinj (by rw [map_zero]; exact hmul)
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (1 : F))) hp0
  simp only [map_add, map_mul, MvPolynomial.eval_X, map_zero] at hev
  norm_num at hev

private lemma case_n3 {F : Type*} [Field F] [CharZero F]
    (D : Derivation F (LVFunctionField F 3) (LVFunctionField F 3))
    (hD : ∀ i : Fin 3, D (lvCoord F 3 i.val) = lvCoord F 3 i.val *
      (lvPartialSum F 3 3 - lvPartialSum F 3 (i.val + 1) - lvPartialSum F 3 i.val))
    (g : LVFunctionField F 3) (hDg : D g = 0) :
    g ∈ IntermediateField.adjoin F (lvIntegralGenerators F 3) := by
  classical
  let L := IntermediateField.adjoin F (lvIntegralGenerators F 3)
  have hL : ∀ x ∈ L, D x = 0 := fun x hx => adjoin_le_ker 3 (by omega) D hD hx
  let x0 := lvCoord F 3 0
  let x1 := lvCoord F 3 1
  let x2 := lvCoord F 3 2
  have hx0_ne : x0 ≠ 0 := lvCoord_ne_zero 3 0 (by omega)
  have hx1_ne : x1 ≠ 0 := lvCoord_ne_zero 3 1 (by omega)
  have hx2_ne : x2 ≠ 0 := lvCoord_ne_zero 3 2 (by omega)
  have hF1_eq : lvForward F 3 1 = x0 * (x2 / x1) := by
    unfold lvForward lvHalf lvPartialSum
    have hIco : Finset.Ico 1 2 = {1} := by decide
    simp [x0, x1, x2, hIco]
  have hF2_eq : lvForward F 3 2 = x0 + x1 + x2 := by
    unfold lvForward lvHalf lvPartialSum
    simp [x0, x1, x2, Finset.sum_range_succ]
  have hF1L : x0 * (x2 / x1) ∈ L := by
    rw [← hF1_eq]; exact lvForward_mem 3 1 (by omega) (by unfold lvHalf; omega)
  have hF2L : x0 + x1 + x2 ∈ L := by
    rw [← hF2_eq]; exact lvForward_mem 3 2 (by omega) (by unfold lvHalf; omega)
  let δ : LVFunctionField F 3 := x0 - x2
  have hδ_ne : δ ≠ 0 := by
    intro h
    have h0 : x0 = x2 := sub_eq_zero.mp h
    dsimp only [x0, x2] at h0
    rw [lvCoord_eq 3 0 (by omega), lvCoord_eq 3 2 (by omega)] at h0
    have hinj := IsFractionRing.injective (MvPolynomial (Fin 3) F) (LVFunctionField F 3)
    have hp := hinj h0
    have hev := congrArg (MvPolynomial.eval (fun k : Fin 3 => if k = 0 then (1 : F) else 0)) hp
    simp at hev
  have hDx0 : D x0 = x0 * (x1 + x2) := by
    have h := hD ⟨0, by omega⟩
    unfold lvPartialSum at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    change D x0 = x0 * (x0 + x1 + x2 - x0 - 0) at h
    rw [h]; ring
  have hDx1 : D x1 = x1 * (x2 - x0) := by
    have h := hD ⟨1, by omega⟩
    unfold lvPartialSum at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    change D x1 = x1 * (x0 + x1 + x2 - (x0 + x1) - x0) at h
    rw [h]; ring
  have hDx2 : D x2 = -x2 * (x0 + x1) := by
    have h := hD ⟨2, by omega⟩
    unfold lvPartialSum at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    change D x2 = x2 * (x0 + x1 + x2 - (x0 + x1 + x2) - (x0 + x1)) at h
    rw [h]; ring
  have hDt_ne : D x1 ≠ 0 := by
    rw [hDx1]
    have : x2 - x0 ≠ 0 := by
      intro h; apply hδ_ne; dsimp [δ]; linear_combination -h
    exact mul_ne_zero hx1_ne this
  let M := IntermediateField.adjoin L ({x1} : Set (LVFunctionField F 3))
  have hδ2_eq : δ ^ 2 = (x0 + x1 + x2 - x1) ^ 2 - 4 * (x0 * (x2 / x1)) * x1 := by
    dsimp [δ]
    field_simp [hx1_ne]
    ring
  have h4L : (4 : LVFunctionField F 3) ∈ L := by simp
  have h2L_mem : (2 : LVFunctionField F 3) ∈ L := by simp
  have hδ2M : δ ^ 2 ∈ M := by
    rw [hδ2_eq]
    have hx1M : x1 ∈ M := IntermediateField.subset_adjoin L _ (Set.mem_singleton _)
    have hF1M : x0 * (x2 / x1) ∈ M := IntermediateField.algebraMap_mem M ⟨_, hF1L⟩
    have hF2M : x0 + x1 + x2 ∈ M := IntermediateField.algebraMap_mem M ⟨_, hF2L⟩
    exact M.sub_mem (M.pow_mem (M.sub_mem hF2M hx1M) 2)
      (M.mul_mem (M.mul_mem (M.algebraMap_mem ⟨4, h4L⟩) hF1M) hx1M)
  let e : Fin 3 ≃ Fin 3 := Equiv.swap (0 : Fin 3) (2 : Fin 3)
  let σPoly : MvPolynomial (Fin 3) F ≃ₐ[F] MvPolynomial (Fin 3) F := MvPolynomial.renameEquiv F e
  let σRing : LVFunctionField F 3 ≃ₐ[F] LVFunctionField F 3 :=
    IsFractionRing.algEquivOfAlgEquiv σPoly
  have hσ_alg : ∀ c : F, σRing (algebraMap F (LVFunctionField F 3) c) = algebraMap F (LVFunctionField F 3) c :=
    σRing.commutes
  have hσx0 : σRing x0 = x2 := by
    dsimp only [x0, x2]
    rw [lvCoord_eq 3 0 (by omega), lvCoord_eq 3 2 (by omega)]
    rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap]
    simp [σPoly, e]
  have hσx1 : σRing x1 = x1 := by
    dsimp only [x1]
    rw [lvCoord_eq 3 1 (by omega)]
    rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap]
    have he1 : e 1 = 1 := by decide
    simp [σPoly, he1]
  have hσx2 : σRing x2 = x0 := by
    dsimp only [x2, x0]
    rw [lvCoord_eq 3 2 (by omega), lvCoord_eq 3 0 (by omega)]
    rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap]
    simp [σPoly, e]
  have hσδ : σRing δ = -δ := by
    dsimp [δ]; rw [map_sub, hσx0, hσx2]; ring
  have hσ_fixes_M : ∀ u ∈ M, σRing u = u := by
    let FixF : IntermediateField F (LVFunctionField F 3) :=
      { carrier := { u | σRing u = u }
        mul_mem' := fun {a b} ha hb => by show σRing (a * b) = a * b; rw [map_mul, ha, hb]
        one_mem' := map_one σRing
        add_mem' := fun {a b} ha hb => by show σRing (a + b) = a + b; rw [map_add, ha, hb]
        zero_mem' := map_zero σRing
        algebraMap_mem' := hσ_alg
        inv_mem' := fun {a} ha => by show σRing a⁻¹ = a⁻¹; rw [map_inv₀, ha] }
    have hLfix : L ≤ FixF := by
      rw [IntermediateField.adjoin_le_iff]
      rintro u (⟨k, hk1, hk2, rfl⟩ | ⟨k, hk1, hk2, rfl⟩)
      · have hk : k = 1 ∨ k = 2 := by unfold lvHalf at hk2; omega
        rcases hk with rfl | rfl
        · show σRing (lvForward F 3 1) = lvForward F 3 1
          rw [hF1_eq, map_mul, map_div₀, hσx0, hσx1, hσx2]; ring
        · show σRing (lvForward F 3 2) = lvForward F 3 2
          rw [hF2_eq, map_add, map_add, hσx0, hσx1, hσx2]; ring
      · unfold lvHalf at hk2; simp at hk1; omega
    let FixL : IntermediateField L (LVFunctionField F 3) :=
      { carrier := FixF.carrier
        mul_mem' := FixF.mul_mem'
        one_mem' := FixF.one_mem'
        add_mem' := FixF.add_mem'
        zero_mem' := FixF.zero_mem'
        algebraMap_mem' := fun c => hLfix c.property
        inv_mem' := FixF.inv_mem' }
    have hMfix : M ≤ FixL := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact hσx1
    intro u hu
    exact hMfix hu
  have hDσ : ∀ u : LVFunctionField F 3, D (σRing u) = -σRing (D u) := by
    let S : IntermediateField F (LVFunctionField F 3) :=
      { carrier := { u | D (σRing u) = -σRing (D u) }
        mul_mem' := fun {a b} ha hb => by
          show D (σRing (a * b)) = -σRing (D (a * b))
          rw [map_mul, D.leibniz, D.leibniz]
          simp only [smul_eq_mul, map_add, map_mul]
          rw [ha, hb]; ring
        one_mem' := by show D (σRing 1) = -σRing (D 1); simp
        add_mem' := fun {a b} ha hb => by
          show D (σRing (a + b)) = -σRing (D (a + b))
          rw [map_add, map_add, map_add, map_add, ha, hb]; ring
        zero_mem' := by show D (σRing 0) = -σRing (D 0); simp
        algebraMap_mem' := fun c => by
          show D (σRing (algebraMap F _ c)) = -σRing (D (algebraMap F _ c))
          rw [hσ_alg, D.map_algebraMap, map_zero, neg_zero]
        inv_mem' := fun {a} ha => by
          show D (σRing a⁻¹) = -σRing (D a⁻¹)
          by_cases h0 : a = 0
          · subst h0; simp
          · have hσ0 : σRing a ≠ 0 := by intro h; exact h0 (σRing.injective (by rw [map_zero]; exact h))
            rw [map_inv₀, deriv_inv_eq D _ hσ0, deriv_inv_eq D _ h0, map_div₀, map_neg, map_pow, ha]
            ring }
    have hStop : S = ⊤ := by
      apply eq_top_of_coords_mem
      intro i hi
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl
      · show D (σRing x0) = -σRing (D x0)
        rw [hσx0, hDx2, hDx0, map_mul, map_add, hσx0, hσx1, hσx2]; ring
      · show D (σRing x1) = -σRing (D x1)
        rw [hσx1, hDx1, map_mul, map_sub, hσx0, hσx1, hσx2]; ring
      · show D (σRing x2) = -σRing (D x2)
        rw [hσx2, hDx0, hDx2, map_mul, map_neg, map_add, hσx0, hσx1, hσx2]; ring
    intro u
    have : u ∈ S := by rw [hStop]; trivial
    exact this
  have hspan : ∀ z : LVFunctionField F 3, ∃ u v : LVFunctionField F 3, u ∈ M ∧ v ∈ M ∧ z = u + v * δ := by
    let Q : IntermediateField F (LVFunctionField F 3) :=
      { carrier := { z | ∃ u v, u ∈ M ∧ v ∈ M ∧ z = u + v * δ }
        mul_mem' := by
          rintro _ _ ⟨u1, v1, hu1, hv1, rfl⟩ ⟨u2, v2, hu2, hv2, rfl⟩
          refine ⟨u1 * u2 + v1 * v2 * δ ^ 2, u1 * v2 + v1 * u2,
            M.add_mem (M.mul_mem hu1 hu2) (M.mul_mem (M.mul_mem hv1 hv2) hδ2M),
            M.add_mem (M.mul_mem hu1 hv2) (M.mul_mem hv1 hu2), by ring⟩
        one_mem' := ⟨1, 0, M.one_mem, M.zero_mem, by ring⟩
        add_mem' := by
          rintro _ _ ⟨u1, v1, hu1, hv1, rfl⟩ ⟨u2, v2, hu2, hv2, rfl⟩
          exact ⟨u1 + u2, v1 + v2, M.add_mem hu1 hu2, M.add_mem hv1 hv2, by ring⟩
        zero_mem' := ⟨0, 0, M.zero_mem, M.zero_mem, by ring⟩
        algebraMap_mem' := fun c => ⟨algebraMap F _ c, 0, M.algebraMap_mem ⟨_, L.algebraMap_mem c⟩, M.zero_mem, by ring⟩
        inv_mem' := by
          rintro _ ⟨u, v, hu, hv, rfl⟩
          by_cases h0 : u + v * δ = 0
          · rw [h0, inv_zero]; exact ⟨0, 0, M.zero_mem, M.zero_mem, by ring⟩
          · have hconj_ne : u - v * δ ≠ 0 := by
              intro hc
              have hσ := congrArg σRing hc
              rw [map_sub, map_mul, hσ_fixes_M u hu, hσ_fixes_M v hv, hσδ, map_zero] at hσ
              exact h0 (by linear_combination hσ)
            have hnorm_ne : u ^ 2 - v ^ 2 * δ ^ 2 ≠ 0 := by
              have : u ^ 2 - v ^ 2 * δ ^ 2 = (u + v * δ) * (u - v * δ) := by ring
              rw [this]; exact mul_ne_zero h0 hconj_ne
            have hnormM : u ^ 2 - v ^ 2 * δ ^ 2 ∈ M :=
              M.sub_mem (M.pow_mem hu 2) (M.mul_mem (M.pow_mem hv 2) hδ2M)
            refine ⟨u / (u ^ 2 - v ^ 2 * δ ^ 2), -v / (u ^ 2 - v ^ 2 * δ ^ 2),
              M.div_mem hu hnormM, M.div_mem (M.neg_mem hv) hnormM, ?_⟩
            field_simp [h0, hnorm_ne]
            ring }
    have hQtop : Q = ⊤ := by
      apply eq_top_of_coords_mem
      intro i hi
      have h2ne : (2 : LVFunctionField F 3) ≠ 0 := two_ne_zero
      have h2M : (2 : LVFunctionField F 3) ∈ M := M.algebraMap_mem ⟨2, h2L_mem⟩
      have hx1M : x1 ∈ M := IntermediateField.subset_adjoin L _ (Set.mem_singleton _)
      have hF2M : x0 + x1 + x2 ∈ M := IntermediateField.algebraMap_mem M ⟨_, hF2L⟩
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl
      · refine ⟨(x0 + x1 + x2 - x1) / 2, 1 / 2, M.div_mem (M.sub_mem hF2M hx1M) h2M, M.div_mem M.one_mem h2M, ?_⟩
        dsimp [δ]; field_simp [h2ne]; ring
      · exact ⟨x1, 0, hx1M, M.zero_mem, by ring⟩
      · refine ⟨(x0 + x1 + x2 - x1) / 2, -1 / 2, M.div_mem (M.sub_mem hF2M hx1M) h2M, M.div_mem (M.neg_mem M.one_mem) h2M, ?_⟩
        dsimp [δ]; field_simp [h2ne]; ring
    intro z
    have : z ∈ Q := by rw [hQtop]; trivial
    exact this
  rcases hspan g with ⟨u, v, huM, hvM, rfl⟩
  have hDσg : D (σRing (u + v * δ)) = 0 := by
    rw [hDσ, hDg, map_zero, neg_zero]
  rw [map_add, map_mul, hσ_fixes_M u huM, hσ_fixes_M v hvM, hσδ] at hDσg
  have hDu : D u = 0 := by
    have h1 : D (u + v * δ) + D (u + v * -δ) = 2 * D u := by
      rw [map_add, map_add, mul_neg, map_neg]; ring
    rw [hDg, hDσg, add_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left two_ne_zero
  have hDvδ : D (v * δ) = 0 := by
    rw [map_add, hDu, zero_add] at hDg
    exact hDg
  have huL : u ∈ L := mem_of_deriv_eq_zero_of_mem_adjoin L D hL x1 hDt_ne u huM hDu
  have hv0 : v = 0 := by
    by_contra hvne
    have hDv2δ2 : D ((v * δ) ^ 2) = 0 := by
      rw [pow_two, D.leibniz, hDvδ]; simp
    have hv2δ2M : (v * δ) ^ 2 ∈ M := by
      rw [mul_pow]; exact M.mul_mem (M.pow_mem hvM 2) hδ2M
    have hcL : (v * δ) ^ 2 ∈ L :=
      mem_of_deriv_eq_zero_of_mem_adjoin L D hL x1 hDt_ne _ hv2δ2M hDv2δ2
    let cL : L := ⟨(v * δ) ^ 2, hcL⟩
    have hcL_ne : cL ≠ 0 := by
      intro hc
      have : (v * δ) ^ 2 = 0 := congrArg Subtype.val hc
      exact mul_ne_zero hvne hδ_ne (eq_zero_of_pow_eq_zero this)
    have htr := transcendental_of_deriv_ne_zero L D hL x1 hDt_ne
    rcases mem_adjoin_simple_iff_ratio L x1 htr v hvM with ⟨p0, q0, hq0, hv_eq⟩
    let d := EuclideanDomain.gcd p0 q0
    have hd0 : d ≠ 0 := fun hd => hq0 (EuclideanDomain.gcd_eq_zero_iff.mp hd).2
    rcases EuclideanDomain.gcd_dvd_left p0 q0 with ⟨p, hp⟩
    rcases EuclideanDomain.gcd_dvd_right p0 q0 with ⟨q, hq⟩
    have hp' : p0 = d * p := hp
    have hq' : q0 = d * q := hq
    have hqne : q ≠ 0 := fun hq0' => hq0 (by rw [hq', hq0', mul_zero])
    have hcop : IsCoprime p q := by
      let a := EuclideanDomain.gcdA p0 q0
      let b := EuclideanDomain.gcdB p0 q0
      have h1 : d = p0 * a + q0 * b := EuclideanDomain.gcd_eq_gcd_ab p0 q0
      rw [hp', hq'] at h1
      refine ⟨a, b, ?_⟩
      exact mul_left_cancel₀ hd0 (by linear_combination -h1)
    have hv_eq' : v = Polynomial.aeval x1 p / Polynomial.aeval x1 q := by
      rw [hv_eq, hp', hq', map_mul, map_mul]
      exact mul_div_mul_left _ _ (htr d hd0)
    let f1 : L := ⟨x0 * (x2 / x1), hF1L⟩
    let f2 : L := ⟨x0 + x1 + x2, hF2L⟩
    let Qp : Polynomial L := (Polynomial.C f2 - Polynomial.X) ^ 2 - Polynomial.C (4 * f1) * Polynomial.X
    have hQp_eval : Polynomial.aeval x1 Qp = δ ^ 2 := by
      dsimp only [Qp]
      simp only [map_sub, map_pow, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      rw [hδ2_eq]
      change (f2.val - x1) ^ 2 - (4 * f1.val) * x1 = _
      ring
    have hpoly_eq : p ^ 2 * Qp = Polynomial.C cL * q ^ 2 := by
      apply sub_eq_zero.mp
      by_contra hne
      apply htr _ hne
      rw [map_sub, map_mul, map_pow, hQp_eval, map_mul, Polynomial.aeval_C, map_pow]
      have hqt : Polynomial.aeval x1 q ≠ 0 := htr q hqne
      have hsq : (Polynomial.aeval x1 p / Polynomial.aeval x1 q) ^ 2 * δ ^ 2 = cL.val := by
        rw [← hv_eq', ← mul_pow]
      rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hqt)] at hsq
      change Polynomial.aeval x1 p ^ 2 * δ ^ 2 - cL.val * Polynomial.aeval x1 q ^ 2 = 0
      exact sub_eq_zero.mpr hsq
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
    have hf1_ne : f1 ≠ 0 := by
      intro h
      have h0 : x0 * (x2 / x1) = 0 := congrArg Subtype.val h
      exact mul_ne_zero hx0_ne (div_ne_zero hx2_ne hx1_ne) h0
    have hsum_ne : f1 + f2 ≠ 0 := fun h => lv3_sum_ne_zero (congrArg Subtype.val h)
    exact no_square_quad f1 f2 cL hcL_ne hf1_ne hsum_ne p q hqne hcop hpoly_eq
  rw [hv0, zero_mul, add_zero]
  exact huL

theorem wishpool_solution : wishpool_target_prop := by
  intro F _ _ n hn D hD g
  constructor
  · intro hDg
    let L := IntermediateField.adjoin F (lvIntegralGenerators F n)
    have hL : ∀ x ∈ L, D x = 0 := fun x hx => adjoin_le_ker n hn D hD hx
    by_cases hn2 : n = 2
    · subst hn2
      have hDt : D (lvCoord F 2 0) ≠ 0 := by
        have h := hD ⟨0, by omega⟩
        unfold lvPartialSum at h
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
        rw [h]
        have : lvCoord F 2 0 + lvCoord F 2 1 - lvCoord F 2 0 - 0 = lvCoord F 2 1 := by ring
        rw [this]
        exact mul_ne_zero (lvCoord_ne_zero 2 0 (by omega)) (lvCoord_ne_zero 2 1 (by omega))
      have htop : IntermediateField.adjoin L ({lvCoord F 2 0} : Set (LVFunctionField F 2)) = ⊤ := by
        let M := (IntermediateField.adjoin L ({lvCoord F 2 0} : Set (LVFunctionField F 2))).restrictScalars F
        have hMtop : M = ⊤ := by
          apply eq_top_of_coords_mem
          intro i hi
          have hx0M : lvCoord F 2 0 ∈ M := IntermediateField.subset_adjoin L _ (Set.mem_singleton _)
          have hF1M : lvCoord F 2 0 + lvCoord F 2 1 ∈ M := by
            have hF1 : lvForward F 2 1 = lvCoord F 2 0 + lvCoord F 2 1 := by
              unfold lvForward lvHalf lvPartialSum; simp [Finset.sum_range_succ]
            rw [← hF1]
            exact IntermediateField.algebraMap_mem (IntermediateField.adjoin L {lvCoord F 2 0})
              ⟨_, lvForward_mem 2 1 (by omega) (by unfold lvHalf; omega)⟩
          have hi2 : i = 0 ∨ i = 1 := by omega
          rcases hi2 with rfl | rfl
          · exact hx0M
          · have : lvCoord F 2 1 = (lvCoord F 2 0 + lvCoord F 2 1) - lvCoord F 2 0 := by ring
            rw [this]; exact M.sub_mem hF1M hx0M
        rw [eq_top_iff]
        intro x _
        have : x ∈ M := by rw [hMtop]; trivial
        exact this
      exact mem_of_deriv_eq_zero_of_mem_adjoin L D hL (lvCoord F 2 0) hDt g (by rw [htop]; trivial) hDg
    · by_cases hn3 : n = 3
      · subst hn3
        exact case_n3 D hD g hDg
      · have hn4 : 4 ≤ n := by omega
        have hDt : D (lvPartialSum F n 2) ≠ 0 := by
          rw [deriv_lvPartialSum n D hD 2 (by omega)]
          exact mul_ne_zero (lvPartialSum_ne_zero n 2 (by omega) (by omega))
            (lvPartialSum_sub_ne_zero n 2 n (by omega) (le_refl n))
        have htop : IntermediateField.adjoin L ({lvPartialSum F n 2} : Set (LVFunctionField F n)) = ⊤ := by
          by_cases hodd : n % 2 = 1
          · exact adjoin_eq_top_odd n (by omega) hodd
          · exact adjoin_eq_top_even n hn4 hodd
        exact mem_of_deriv_eq_zero_of_mem_adjoin L D hL (lvPartialSum F n 2) hDt g (by rw [htop]; trivial) hDg
  · intro hg
    exact adjoin_le_ker n hn D hD hg
