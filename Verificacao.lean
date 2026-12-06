/-
Verificacao.lean — lista os axiomas usados pelos teoremas principais de todos os módulos.
Saída esperada para cada um: `[propext, Classical.choice, Quot.sound]` (ou um subconjunto).
-/
import Gilbreath

-- Teorema inverso no objeto e persistência
#print axioms TeoremaInverso.operacao_no_centro
#print axioms TeoremaInverso.teoremaA1
#print axioms TeoremaInverso.teoremaA2
#print axioms TeoremaInverso.B1
#print axioms TeoremaInverso.B2
#print axioms TeoremaInverso.B3
#print axioms TeoremaInverso.B4
#print axioms TeoremaInverso.cone_de_sierpinski
-- Código do crivo por volta
#print axioms LinhasDoCodigo.contagem_por_volta
#print axioms LinhasDoCodigo.contagem_nas_posicoes
#print axioms LinhasDoCodigo.cancelamento_no_codigo
-- Seção 3 de Chase–Hunter–Tao
#print axioms GilbreathCHT.heranca_le
#print axioms GilbreathCHT.parentesco
#print axioms GilbreathCHT.separacao_dir
#print axioms GilbreathCHT.separacao_esq
#print axioms GilbreathCHT.existe_torre_atingida
#print axioms GilbreathCHT.torre_sombra_grande
-- Seção 5 de Chase–Hunter–Tao (critério determinístico, Teorema 1.6)
#print axioms GilbreathCHT.lema_5_1
#print axioms GilbreathCHT.monotonicidade_estrita_esq
#print axioms GilbreathCHT.monotonicidade_estrita_dir
#print axioms GilbreathCHT.bloco_pequeno_ou_enorme
#print axioms GilbreathCHT.teorema_1_6
-- Cortes nos primos
#print axioms GilbreathCHT.B5_prof1_div
#print axioms GilbreathCHT.B6_prof1_topo
#print axioms GilbreathCHT.B7_prof2_zeros
#print axioms GilbreathCHT.E_invariante_shift
#print axioms GilbreathCHT.dif_invariante_sinal
#print axioms GilbreathCHT.ponte_palavra_circular_caixa
#print axioms GilbreathCHT.coprimo_primorial_primo
#print axioms GilbreathCHT.caixa_completa_equivalencia
-- Seção 4 de Chase–Hunter–Tao (torres, Teorema 1.3)
#print axioms GilbreathCHT.lema_4_4_altura
#print axioms GilbreathCHT.contagem_torres_real
#print axioms GilbreathCHT.lema_4_3_geral
#print axioms GilbreathCHT.proposicao_4_1_geral
#print axioms GilbreathCHT.teorema_1_3_geral
-- Ferramentas de probabilidade
#print axioms GilbreathCHT.fuga_geom_indep
#print axioms GilbreathCHT.fuga_periodica
#print axioms GilbreathCHT.fuga_restrita
#print axioms GilbreathCHT.cauda_geom_ae
-- Teorema 1.2 e o modelo da roda
#print axioms GilbreathCHT.teorema_1_2_cramer
#print axioms GilbreathCHT.tRoda_eq_Z
#print axioms GilbreathCHT.tRoda_primorial
#print axioms GilbreathCHT.fuga_frente
#print axioms GilbreathCHT.fuga_tras
#print axioms GilbreathCHT.XR_eq_lacuna
#print axioms GilbreathCHT.fugaCondicional_roda
#print axioms GilbreathCHT.gilbreath_roda_unif
#print axioms GilbreathCHT.gilbreath_roda
#print axioms GilbreathCHT.gilbreath_roda_primorial
-- Absorção da borda esquerda e propriedades exatas da palavra circular W_M
#print axioms GilbreathCHT.diagonal_zeros_forca_bloco_horizontal
#print axioms GilbreathCHT.absorcao_uma_coluna
#print axioms GilbreathCHT.teorema_absorcao_borda_esquerda
#print axioms GilbreathCHT.teorema_absorcao_palavra_circular
#print axioms GilbreathCHT.soma_palavra_roda
#print axioms GilbreathCHT.soma_palavra_primorial_impar
#print axioms GilbreathCHT.simetria_unidades_roda
#print axioms GilbreathCHT.palindromo_palavra_roda
#print axioms GilbreathCHT.palindromo_palavra_roda_mod
#print axioms GilbreathCHT.ducci_preserva_palindromo
#print axioms GilbreathCHT.ducci_zeros_antipodas_par
#print axioms GilbreathCHT.ducci_zeros_antipodas_primorial
-- Modelo de Cramér–Granville com nível de crivo crescente M k → ∞
#print axioms GilbreathCHT.liftFibra_compat
#print axioms GilbreathCHT.SistemaEpocas.medida_epoca_uniforme
#print axioms GilbreathCHT.SistemaEpocas.fugaCondicional_epoca
#print axioms GilbreathCHT.SistemaEpocas.gilbreath_roda_crescente_unif
#print axioms GilbreathCHT.SistemaEpocas.gilbreath_roda_crescente
#print axioms GilbreathCHT.sistemaPrimorial_todo_primo_entra
#print axioms GilbreathCHT.gilbreath_roda_primorial_crescente
-- Estrutura da Caixa Completa: assimetria DC, constante 2·C₂, última faixa e forma bilinear de Chowla
#print axioms GilbreathCHT.holder_cubo_finset
#print axioms GilbreathCHT.dc_valor_cota_inferior
#print axioms GilbreathCHT.assimetria_dc_sem_minimos
#print axioms GilbreathCHT.cancelamento_dc_implica_infinitos_minimos
#print axioms GilbreathCHT.razao_densidades_roda
#print axioms GilbreathCHT.ultima_faixa_cofator_primo
#print axioms GilbreathCHT.caixa_no_maximo_um_primo_grande
#print axioms GilbreathCHT.liouville_caixa_completa
#print axioms GilbreathCHT.cofator_pequeno_na_caixa_anterior
#print axioms GilbreathCHT.unicidade_matriz_det2_caixa
#print axioms GilbreathCHT.canal_PP_estrutura
#print axioms GilbreathCHT.chowla_canal_PP_bilinear
