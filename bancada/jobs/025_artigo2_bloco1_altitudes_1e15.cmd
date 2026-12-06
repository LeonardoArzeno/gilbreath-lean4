@echo off
rem Artigo 2 - Bloco 1 (32 threads): Escada de altitudes 1e10..1e15 (W=2e9, 48 tarefas Welch 2^20 em paralelo).
cd /d "%~dp0.."
findstr /l /c:"TODOS_PORTOES_ARTIGO2_OK" logs\022_artigo2_portoes.cmd.log >nul
if errorlevel 1 (echo PORTAO FALHOU: 022 nao terminou OK. & exit /b 11)
findstr /l /c:"[1e8 s= 1 dmin= 4] mov=225579 desl=4 cont=1 zeros=0" logs\022_artigo2_portoes.cmd.log >nul
if errorlevel 1 (echo PORTAO FALHOU: bloco1 s=1 em 1e8 nao bateu. & exit /b 12)
findstr /l /c:"[1e8 s= 8 dmin=18] mov=2736645 desl=113412 cont=6301 zeros=0" logs\022_artigo2_portoes.cmd.log >nul
if errorlevel 1 (echo PORTAO FALHOU: bloco1 s=8 em 1e8 nao bateu. & exit /b 13)
findstr /l /c:"lin=28 (13333Hz +17.9dB)" logs\022_artigo2_portoes.cmd.log >nul
if errorlevel 1 (echo PORTAO FALHOU: linhas finas em 1e8 s=1 nao bateram 28. & exit /b 14)
echo portoes ok; rodando Bloco 1 (1e10..1e15) com 32 fios
cd /d artigo2_runs
echo inicio %date% %time%
.\bloco1_altitudes.exe run 32 saida_bloco1_1e15
echo rc=%errorlevel%
echo fim    %date% %time%

