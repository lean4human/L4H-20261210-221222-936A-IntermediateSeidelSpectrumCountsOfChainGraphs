import Target

open Matrix Polynomial

private def S : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, -1, 1, 1, -1, -1, 1, -1, -1;
    -1, 0, 1, 1, 1, 1, 1, 1, 1;
    1, 1, 0, 1, -1, -1, 1, -1, -1;
    1, 1, 1, 0, -1, -1, 1, -1, -1;
    -1, 1, -1, -1, 0, 1, 1, 1, 1;
    -1, 1, -1, -1, 1, 0, 1, 1, 1;
    1, 1, 1, 1, 1, 1, 0, -1, -1;
    -1, 1, -1, -1, 1, 1, -1, 0, 1;
    -1, 1, -1, -1, 1, 1, -1, 1, 0]

private def P : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, 0, 1, 1, 0, -1, 0, 0, -8;
    0, 0, 0, 0, 1, -3, 2, -2, 2;
    -1, 0, 0, 0, -1, 2, 1, -3, -9;
    1, 0, 0, 0, -1, 2, 1, -3, -9;
    0, -1, 0, 0, -1, 1, 1, 3, 9;
    0, 1, 0, 0, -1, 1, 1, 3, 9;
    0, 0, 0, 0, 1, 0, 2, 2, -2;
    0, 0, 1, 0, 0, 1, 0, 0, 8;
    0, 0, 0, 1, 0, 1, 0, 0, 8]

private def Q : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, 0, -204, 204, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -204, 204, 0, 0, 0;
    136, 0, 0, 0, 0, 0, 0, 272, -136;
    136, 0, 0, 0, 0, 0, 0, -136, 272;
    -72, -40, -32, -32, -104, -104, 176, 72, 72;
    -48, -72, 24, 24, -24, -24, 72, 48, 48;
    0, 68, 34, 34, 34, 34, 68, 0, 0;
    25, -39, -21, -21, 21, 21, 39, -25, -25;
    -11, 9, -3, -3, 3, 3, -9, 11, 11]

private def D : Matrix (Fin 9) (Fin 9) ℤ :=
  !![-1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -3, 0, 0, 0, 0;
    0, 0, 0, 0, 0, -3, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 3, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, -4;
    0, 0, 0, 0, 0, 0, 0, 1, 7]

private theorem intertwines : S * P = P * D := by
  have h : ∀ i j : Fin 9, (S * P) i j = (P * D) i j := by decide
  exact Matrix.ext h

private theorem inverse_scaled : P * Q = 408 • (1 : Matrix (Fin 9) (Fin 9) ℤ) := by
  have h : ∀ i j : Fin 9, (P * Q) i j = (408 • (1 : Matrix (Fin 9) (Fin 9) ℤ)) i j := by
    decide
  exact Matrix.ext h

private def realMatrix (M : Matrix (Fin 9) (Fin 9) ℤ) : Matrix (Fin 9) (Fin 9) ℝ :=
  M.map (Int.castRingHom ℝ)


private theorem inverse_scaled_left : Q * P = 408 • (1 : Matrix (Fin 9) (Fin 9) ℤ) := by
  have h : ∀ i j : Fin 9, (Q * P) i j = (408 • (1 : Matrix (Fin 9) (Fin 9) ℤ)) i j := by
    decide
  exact Matrix.ext h

private theorem scaled_product (A B : Matrix (Fin 9) (Fin 9) ℤ)
    (h : A * B = 408 • (1 : Matrix (Fin 9) (Fin 9) ℤ)) :
    realMatrix A * realMatrix B = (408 : ℕ) • (1 : Matrix (Fin 9) (Fin 9) ℝ) := by
  change A.map (Int.castRingHom ℝ) * B.map (Int.castRingHom ℝ) = _
  rw [← Matrix.map_mul, h]
  ext i j
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply]
  by_cases he : i = j <;> simp [Matrix.one_apply, he]

private theorem charpoly_eq : (realMatrix S).charpoly = (realMatrix D).charpoly := by
  let u : Matrix (Fin 9) (Fin 9) ℝ := (408 : ℝ)⁻¹ • realMatrix Q
  have h₁ : realMatrix S * realMatrix P = realMatrix P * realMatrix D := by
    simpa only [realMatrix, Matrix.map_mul] using congrArg realMatrix intertwines
  have h₂ : realMatrix P * u = 1 := by
    change realMatrix P * ((408 : ℝ)⁻¹ • realMatrix Q) = 1
    rw [Matrix.mul_smul, scaled_product _ _ inverse_scaled]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact (show (408 : ℝ)⁻¹ • ((408 : ℝ) • (1 : Matrix (Fin 9) (Fin 9) ℝ)) = 1 by
      rw [smul_smul]
      norm_num)
  have h₃ : u * realMatrix P = 1 := by
    change ((408 : ℝ)⁻¹ • realMatrix Q) * realMatrix P = 1
    rw [Matrix.smul_mul, scaled_product _ _ inverse_scaled_left]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact (show (408 : ℝ)⁻¹ • ((408 : ℝ) • (1 : Matrix (Fin 9) (Fin 9) ℝ)) = 1 by
      rw [smul_smul]
      norm_num)
  calc
    _ = ((realMatrix S * realMatrix P) * u).charpoly := by rw [mul_assoc, h₂, mul_one]
    _ = ((realMatrix P * realMatrix D) * u).charpoly := by rw [h₁]
    _ = (u * (realMatrix P * realMatrix D)).charpoly := Matrix.charpoly_mul_comm _ _
    _ = _ := by rw [← mul_assoc, h₃, one_mul]

private def diagonalEntries : Fin 7 → ℤ := ![-1, -1, -1, -1, -3, -3, 3]

private def companion : Matrix (Fin 2) (Fin 2) ℤ := !![0, -4; 1, 7]

private def blocks : Matrix (Fin 7 ⊕ Fin 2) (Fin 7 ⊕ Fin 2) ℤ :=
  Matrix.fromBlocks (Matrix.diagonal diagonalEntries) 0 0 companion

private theorem D_reindex : D = Matrix.reindex finSumFinEquiv finSumFinEquiv blocks := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private theorem diagonal_factor :
    (∏ i : Fin 7, (X - C (diagonalEntries i))) =
      (X - C (-1 : ℤ)) ^ 4 * (X - C (-3 : ℤ)) ^ 2 * (X - C (3 : ℤ)) := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, diagonalEntries, Matrix.cons_val_zero,
    Matrix.cons_val_succ, mul_one]
  ring

private theorem companion_factor :
    companion.charpoly = X ^ 2 - C (7 : ℤ) * X + C (4 : ℤ) := by
  have htrace : companion.trace = 7 := by decide
  have hdet : companion.det = 4 := by rw [Matrix.det_fin_two]; decide
  rw [Matrix.charpoly_fin_two, htrace, hdet]

private theorem charpoly_D_int :
    D.charpoly = (X - C (-1 : ℤ)) ^ 4 * (X - C (-3 : ℤ)) ^ 2 * (X - C (3 : ℤ)) *
      (X ^ 2 - C (7 : ℤ) * X + C (4 : ℤ)) := by
  calc
    _ = (Matrix.reindex finSumFinEquiv finSumFinEquiv blocks).charpoly :=
      congrArg Matrix.charpoly D_reindex
    _ = blocks.charpoly := Matrix.charpoly_reindex finSumFinEquiv blocks
    _ = (Matrix.diagonal diagonalEntries).charpoly * companion.charpoly :=
      Matrix.charpoly_fromBlocks_zero₁₂ (Matrix.diagonal diagonalEntries) 0 companion
    _ = _ := congrArg₂ (· * ·)
      ((Matrix.charpoly_diagonal diagonalEntries).trans diagonal_factor) companion_factor

private noncomputable def lowerRoot : ℝ := (7 - Real.sqrt 33) / 2

private noncomputable def upperRoot : ℝ := (7 + Real.sqrt 33) / 2

private theorem quadratic_factors :
    (X : ℝ[X]) ^ 2 - C (7 : ℝ) * X + C (4 : ℝ) =
      (X - C lowerRoot) * (X - C upperRoot) := by
  have hsum : lowerRoot + upperRoot = 7 := by unfold lowerRoot upperRoot; ring
  have hsq : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hprod : lowerRoot * upperRoot = 4 := by
    unfold lowerRoot upperRoot
    nlinarith
  rw [← hsum, ← hprod, Polynomial.C_add, Polynomial.C_mul]
  ring

private theorem charpoly_S :
    (realMatrix S).charpoly =
      (X - C (-1 : ℝ)) ^ 4 * (X - C (-3 : ℝ)) ^ 2 * (X - C (3 : ℝ)) *
        ((X - C lowerRoot) * (X - C upperRoot)) := by
  rw [charpoly_eq, realMatrix, Matrix.charpoly_map, charpoly_D_int]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom]
  norm_num only [Int.cast_neg, Int.cast_one, Int.cast_ofNat]
  rw [quadratic_factors]

private theorem distinct_roots : (realMatrix S).charpoly.roots.toFinset.card = 5 := by
  classical
  have hNZ : (realMatrix S).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hset : (realMatrix S).charpoly.roots.toFinset =
      {(-1 : ℝ), -3, 3, lowerRoot, upperRoot} := by
    ext x
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hNZ, Polynomial.IsRoot.def, charpoly_S]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff (by decide : 4 ≠ 0),
      pow_eq_zero_iff (by decide : 2 ≠ 0), sub_eq_zero, Finset.mem_insert,
      Finset.mem_singleton, or_assoc]
  rw [hset]
  have hsq : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hlo : 5 < Real.sqrt 33 := by nlinarith [Real.sqrt_nonneg (33 : ℝ)]
  have hhi : Real.sqrt 33 < 6 := by nlinarith [Real.sqrt_nonneg (33 : ℝ)]
  have h₁ : (-1 : ℝ) ≠ lowerRoot := by unfold lowerRoot; linarith
  have h₂ : (-1 : ℝ) ≠ upperRoot := by unfold upperRoot; linarith
  have h₃ : (-3 : ℝ) ≠ lowerRoot := by unfold lowerRoot; linarith
  have h₄ : (-3 : ℝ) ≠ upperRoot := by unfold upperRoot; linarith
  have h₅ : (3 : ℝ) ≠ lowerRoot := by unfold lowerRoot; linarith
  have h₆ : (3 : ℝ) ≠ upperRoot := by unfold upperRoot; linarith
  have h₇ : lowerRoot ≠ upperRoot := by unfold lowerRoot upperRoot; linarith
  norm_num [Finset.card_insert_of_notMem, h₁, h₂, h₃, h₄, h₅, h₆, h₇]

private def leftSizes : Fin 3 → ℕ := ![1, 2, 1]

private def rightSizes : Fin 3 → ℕ := ![1, 2, 2]

private def bits : List Bool :=
  (List.ofFn fun i : Fin 3 =>
    List.replicate (leftSizes i) false ++ List.replicate (rightSizes i) true).flatten

private def seidelEntry (u v : Fin bits.length) : ℤ :=
  if u = v then 0 else if
      (u < v ∧ bits.get u = false ∧ bits.get v = true) ∨
      (v < u ∧ bits.get v = false ∧ bits.get u = true) then -1 else 1

private theorem entries_match (u v : Fin 9) : S u v = seidelEntry u v := by
  fin_cases u <;> fin_cases v <;> decide

theorem wishpool_solution : wishpool_target_prop := by
  classical
  refine ⟨3, leftSizes, rightSizes, by decide, by decide, by decide, ?_⟩
  let M : Matrix (Fin 9) (Fin 9) ℝ :=
    Matrix.of fun (u v : Fin bits.length) =>
      if u = v then 0 else if
        (u < v ∧ bits.get u = false ∧ bits.get v = true) ∨
        (v < u ∧ bits.get v = false ∧ bits.get u = true) then -1 else 1
  have heq : M = realMatrix S := by
    ext u v
    rw [realMatrix, Matrix.map_apply, entries_match]
    change (if u = v then 0 else if
      (u < v ∧ bits.get u = false ∧ bits.get v = true) ∨
      (v < u ∧ bits.get v = false ∧ bits.get u = true) then -1 else 1) =
      (seidelEntry u v : ℝ)
    unfold seidelEntry
    split_ifs <;> norm_num <;> contradiction
  change 4 < M.charpoly.roots.toFinset.card ∧ M.charpoly.roots.toFinset.card < 6
  rw [heq, distinct_roots]
  decide
