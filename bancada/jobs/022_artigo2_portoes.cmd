@echo off
rem Portao de verificacao na bancada (32 threads) para os 3 executaveis de artigo2_runs.
rem Os jobs 023, 024 e 025 so iniciam se todos os 3 portoes baterem aqui.
reg add "HKCU\Software\Microsoft\Windows\Windows Error Reporting" /v DontShowUI /t REG_DWORD /d 1 /f >nul
cd /d "%~dp0..\artigo2_runs"
echo inicio %date% %time%
echo === PORTAO A (bloco1 em 1e8, 32 fios) ===
.\bloco1_altitudes.exe portao 32 portao_b1
if errorlevel 1 (echo FALHA PORTAO A rc=%errorlevel% & exit /b 11)
echo === PORTAO B (bloco2 em 1e8, 1 fio vs 32 fios) ===
.\bloco2_continuo_dc.exe 1e8 32 portao_b2
if errorlevel 1 (echo FALHA PORTAO B rc=%errorlevel% & exit /b 12)
echo === PORTAO C (bloco3 em N=1000 e P(7..19), 32 fios) ===
.\bloco3_caixa_roda.exe portao 32 portao_b3
if errorlevel 1 (echo FALHA PORTAO C rc=%errorlevel% & exit /b 13)
echo TODOS_PORTOES_ARTIGO2_OK
echo fim    %date% %time%
