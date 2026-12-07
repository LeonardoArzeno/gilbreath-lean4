# Compila todos os módulos do projeto, em ordem de dependência, sem `lake build`
# (o `lake build` tentaria recompilar o Mathlib). Gera os .olean em .lake\build\lib\lean\Gilbreath
# e termina com Verificacao.lean, que imprime os axiomas dos teoremas principais.
# Uso (PowerShell, na raiz do projeto):  powershell -ExecutionPolicy Bypass -File .\compila_tudo.ps1

$env:PATH = "$env:USERPROFILE\.elan\bin;" + $env:PATH
Set-Location $PSScriptRoot
New-Item -ItemType Directory -Force .lake\build\lib\lean\Gilbreath | Out-Null

$modulos = @(
  'TeoremaInverso', 'Persistencia', 'BaseCombinatoria', 'CriterioDeterministico',
  'LinhasDoCodigo', 'CortesNosPrimos', 'ContagemTorres', 'FugaGeometrica', 'CramerGranville',
  'AbsorcaoCaixa', 'FugaLocal', 'RodaCrescente', 'CaixaEstrutura'
)

$falhou = $false
foreach ($m in $modulos) {
  $t = Get-Date
  $saida = & lake env lean --root=. -o ".lake/build/lib/lean/Gilbreath/$m.olean" "Gilbreath/$m.lean"
  $rc = $LASTEXITCODE
  "== {0}: rc = {1}, {2:N0} s" -f $m, $rc, ((Get-Date) - $t).TotalSeconds
  if ($saida) { $saida }
  if ($rc -ne 0) { $falhou = $true; break }
}

if (-not $falhou) {
  $t = Get-Date
  $saida = & lake env lean --root=. -o .lake/build/lib/lean/Gilbreath.olean Gilbreath.lean
  "== Gilbreath.lean: rc = {0}, {1:N0} s" -f $LASTEXITCODE, ((Get-Date) - $t).TotalSeconds
  if ($saida) { $saida }
  $t = Get-Date
  $saida = & lake env lean Verificacao.lean
  "== Verificacao.lean: rc = {0}, {1:N0} s" -f $LASTEXITCODE, ((Get-Date) - $t).TotalSeconds
  $saida
}
